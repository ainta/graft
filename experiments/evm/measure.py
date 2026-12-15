"""Profile both verifier runtimes on exactly the same ABI and transaction model."""
from graft import *
from execute import VM,calldata,run,b32
import csv,statistics as st,os
GP3=True
os.environ['BENCH_RAW']='1'
if GP3:
 from ethereum import Contract as Verifier, EthReference, profiles
folder=here/'data'/('eth' if GP3 else '')
import check
import reference
sys.path.insert(0,str(HERE/'official'))
import sphincs
def decode(n):
 return n if type(n) is int else int.from_bytes(n,'big')
class Recorder:
 def __init__(self):
    self.inputs=[]
    self.opcodes=VM.state.computation_class.opcodes
    self.previous=self.opcodes[32]
 def __enter__(self):
    self.opcodes[32]=self.save
    return self.inputs
 def __exit__(self,*args):
    self.opcodes[32]=self.previous
 def save(self,computation):
    a,b=computation._stack.values[-2:]
    self.previous(computation=computation)
    self.inputs.append(computation.memory_read_bytes(decode(b),decode(a)))
def trace(pk,msg,sig,p,inputs):
 original=reference.H
 it=iter(inputs)
 def rec(data):
    assert data==next(it)
    return original(data)
 reference.H=check.H=rec
 try:
    assert (EthReference if GP3 else reference.Reference)(p,pk).verify(msg,sig)
 finally:reference.H=check.H=original
 assert next(it,None) is None
def one(idx,n):
 p=next((p for p in profiles if p.id==idx),None)
 name=p.name if p else 'lean'
 size=p.size if p else 5646
 path=(folder if p else here/'data')/'batches'/(str(idx)+'.bin')
 if GP3 and os.environ.get("BENCH_RAW"):
    path=folder/f'p{idx}.raw'
 code=bytes.fromhex((HERE/(('K' if GP3 and p else '')+name+'.hex')).read_text())
 if p:assert code==Verifier(p).build()
 rows=[]
 with path.open('rb') as f:
    for i in range(n):
        data=f.read(72+size)
        assert len(data)==72+size
        pk,m,sig=data[:36],data[36:72],data[72:]
        if GP3 and os.environ.get("BENCH_RAW"):
            assert m==bytes(range(32))+(i^0x20212223).to_bytes(4,'big')
        else:assert m==i.to_bytes(8,'little')+bytes([0xc5])*28
        cd=calldata(pk,m,sig,k=17 if p else 18)
        with Recorder() as inputs:
            result,gas=run(code,cd)
        assert result==b32(1),(idx,i)
        assert sum(1+len(x)//136 for x in inputs)==(p.verify-(0 if GP3 else 2) if p else 829)
        if p:trace(pk,m,sig,p,inputs)
        elif i<2:assert sphincs.verify(pk,m,sig)
        if i==0:
            for j in [4,36,68,100,196,220,227,228,196+size-1]:
                bad=bytearray(cd);bad[j]^=0x80
                assert run(code,bytes(bad))[0]!=b32(1)
        floor=15000+64*len(cd)
        fee=15000+16*len(cd)-12*cd.count(0)+gas
        rows.append(dict(scheme=name,sample=i,code=len(code),calldata=len(cd),zero=cd.count(0),keccak256=len(inputs),software_shake=2 if p and not GP3 else 0,runtime=gas,floor=floor,normal=fee,model=max(floor,fee)))
 with (folder/(('samples_' if os.environ.get('BENCH_RAW') else 'evm_')+name+'.csv')).open('w') as f:
    w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
 print(name,n,rows[0]['code'],rows[0]['calldata'],rows[0]['keccak256'],min(r['runtime'] for r in rows),round(st.fmean(r['runtime'] for r in rows)),max(r['runtime'] for r in rows),rows[0]['floor'],round(st.fmean(r['model'] for r in rows)),flush=True)
if __name__=='__main__':
 for idx in sys.argv[2:]:one(int(idx),int(sys.argv[1]))

