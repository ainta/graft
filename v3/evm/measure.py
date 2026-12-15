"""Run local pure verifier bytecode with py-evm. No account or chain state is queried."""
import sys,json,hashlib,csv,statistics
from pathlib import Path
from eth.chains.base import MiningChain
from eth.db.atomic import AtomicDB
from eth.vm.forks.cancun import CancunVM
from eth.exceptions import Revert
from frames import H,PROFILE,records,ROOT,costs,template,proofAddress,compute
import gp5
from contract import Verifier
D=ROOT/'result/evm'
D.mkdir(exist_ok=True,parents=True)
class Chain(MiningChain):
    vm_configuration=((0,CancunVM),)
VM=Chain.from_genesis(AtomicDB(),dict(difficulty=0,gas_limit=80_000_000,timestamp=1)).get_vm()
def number(v):return v if type(v)==int else int.from_bytes(v,'big')
class Trace:
    def __enter__(self):
        self.inputs=[]
        self.ops=VM.state.computation_class.opcodes
        self.old=self.ops[32]
        self.ops[32]=self.save
        return self.inputs
    def save(self,computation):
        a,b=computation._stack.values[-2:]
        self.old(computation=computation)
        self.inputs.append(computation.memory_read_bytes(number(b),number(a)))
    def __exit__(self,*args):self.ops[32]=self.old
def call(code,data,j,accept=True,reference=False):
    a=proofAddress(j)
    tx=VM.execute_bytecode(origin=b'\x21'*20,gas_price=0,gas=1_000_000,to=a,
        sender=b'\x21'*20,value=0,data=data,code=code,code_address=a)
    if accept:
        assert not tx.is_error and tx.output==((1).to_bytes(32,'big') if reference else b''),(j,str(tx._error) if tx.is_error else tx.output.hex())
    else:
        assert tx.is_error and isinstance(tx._error,Revert),(j,'expected revert')
    return tx.get_gas_used()
def abi(pk,msg,sig):
    # Same padded ABI as the reference contract.
    word=lambda z:z.to_bytes(32,'big')
    return (H(b'verify(bytes32,bytes32,bytes32,bytes32,bytes)')[:4]+pk[:20].ljust(32,b'\0')+
          pk[20:].ljust(32,b'\0')+msg.ljust(64,b'\0')+word(160)+word(len(sig))+sig+bytes(-len(sig)%32))
def measure(j):
    if j>1:
        p=PROFILE[j]
        code=Verifier(p).build()
        (D/f'p{j}.hex').write_text(code.hex()+'\n')
    else:
        code=bytes.fromhex((D/'p0.hex').read_text())
        contract=bytes.fromhex((D/'reference.hex').read_text())
    assert len(code)<=24576
    rows=[]
    for i,(tx,pk,msg,sig) in enumerate(records(j)):
        assert msg[-8:]==bytes(8)
        data=H(pk)+msg[:32]+pk+sig
        if i==0:
            for off in (0,31,32,63,64,82,83,103,104,127,135,136,len(data)//2,len(data)-1):
                mod=bytearray(data);mod[off]^=1;call(code,bytes(mod),j,False)
            call(code,data[:-1],j,False);call(code,data+b'\x00',j,False)
            if j>1:
                mod=bytearray(data);mod[103]^=1;mod[:32]=H(bytes(mod[64:104]))
                call(code,bytes(mod),j,False)
        with Trace() as q:
            gas=call(code,data,j)
        calls=len(q)
        permutations=sum(1+len(v)//136 for v in q)
        expected=p.verify if j>1 else 920
        assert permutations==expected+1 and q[0]==pk,(j,permutations,calls)
        if j>1:
            # Match every Keccak preimage in order, beyond merely checking the result.
            a=iter(q[1:])
            def record(b):
                assert next(a)==b
                return H(b)
            gp5.H=record
            try:assert gp5.Reference(p,pk).verify(msg,sig) and next(a,None) is None
            finally:gp5.H=H
        ref=None
        if j<=1:
            x=abi(pk,msg,sig);ref=call(contract,x,j,True,True)
            assert len(x)==6980 and ref<=91330
        est=25.5*permutations
        z=costs(tx)
        assert gas+3100<=tx[4][0][3][0],(j,gas)
        rows.append(dict(id=j,name=p.name if j>1 else 'leanSPHINCS-160',i=i,
             sig_bytes=len(sig),code_bytes=len(code),pure_exec=gas,abi_exec=ref,
             calls_including_key=calls,permutations_including_key=permutations,illustrative_native=est,
             **z))
    print(j,'verified',len(rows),'code bytes',len(code),'pure exec range',min(x['pure_exec'] for x in rows),
        max(x['pure_exec'] for x in rows),'floor',rows[0]['floor'],'wire',rows[0]['wire_bytes'],flush=True)
    with (D/f'p{j}.csv').open('w') as f:
        out=csv.DictWriter(f,fieldnames=rows[0])
        out.writeheader();out.writerows(rows)
    return rows
if __name__=='__main__':
    if not __debug__:raise SystemExit('Requires assertions')
    for t in sys.argv[1:]:measure(int(t))

