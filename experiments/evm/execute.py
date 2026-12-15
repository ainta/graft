"""Run verifier bytecode in an ephemeral py-evm Cancun VM without a network."""
from pathlib import Path
import sys,json,hashlib
from Crypto.Hash import keccak
from eth.chains.base import MiningChain
from eth.db.atomic import AtomicDB
from eth.vm.forks.cancun import CancunVM

class Chain(MiningChain):
    vm_configuration=((0,CancunVM),)

VM=Chain.from_genesis(AtomicDB(),dict(difficulty=0,gas_limit=80_000_000,timestamp=1)).get_vm()
DEST=b'\x11'*20
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
NAME=b'verify(bytes32,bytes32,bytes32,bytes32,bytes)'
SELECTOR=keccak.new(digest_bits=256,data=NAME).digest()[:4]
def b32(n):return n.to_bytes(32,'big')
def run(code,data):
    call=VM.execute_bytecode(origin=b'\x22'*20,gas_price=0,gas=10_000_000,to=DEST,
                            sender=b'\x22'*20,value=0,data=data,code=code,code_address=DEST)
    if call.is_error:
        raise RuntimeError(str(call._error))
    return call.output,call.get_gas_used()

def calldata(pk,m,s,k=17):
    return SELECTOR+pk[:k].ljust(32,b'\0')+pk[k:].ljust(32,b'\0')+m.ljust(64,b'\0')+b32(160)+b32(len(s))+s+b'\0'*(-len(s)%32)
def vector(name):
    kat=json.loads((ROOT/'data'/(name+'.json')).read_text())
    return tuple(bytes.fromhex(kat[k]) for k in ['pk','message','signature'])
def one(name):
    code=bytes.fromhex((HERE/(name+'.hex')).read_text())
    cd=calldata(*vector(name),18 if name=='lean' else 17)
    result,gas=run(code,cd)
    print(name,'runtime length',len(code),'calldata',len(cd),'ok',result.hex(),'runtime gas',gas,flush=True)
    return result==b32(1)
if __name__=='__main__':
    for name in sys.argv[1:]:
        if not one(name): raise ValueError('accepted vector rejected')
