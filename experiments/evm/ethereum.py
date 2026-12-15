"""Fixed-message GP3, same ABI as the reference Solidity verifier."""
from graft import Verifier,run,calldata,b32,HERE,SIG
from gp3 import profiles,EthReference,here
import sys
class Contract(Verifier):
 def prefix(self):
    return int.from_bytes(b'GP\x03'+bytes([self.p.id]),'big')<<224
 def challenge(self):
    self(4,'CALLDATALOAD',32,'SHR',self.prefix(),'OR')
    self('DUP1',self.pfx,'MSTORE',3<<80,'OR',0,'MSTORE')
    for src,dest in [(36,32),(68,51),(100,83),(SIG,87)]:
        self(src,'CALLDATALOAD',dest,'MSTORE')
    self(115,0,'HASH')
    self.check_threshold(self.p.M)
def test(p):
 v=Contract(p)
 code=v.build()
 (HERE/('K'+p.name+'.hex')).write_text(code.hex()+'\n')
 data=here/'data'/'eth'
 raw=(data/f'p{p.id}.raw').read_bytes()
 pk=raw[:36]
 sig=raw[72:72+p.size]
 m=bytes(range(36))
 cd=calldata(pk,m,sig,17)
 result,gas=run(code,cd)
 print(p.name,len(code),len(cd),int.from_bytes(result,'big'),gas,flush=True)
 assert result==b32(1)
 assert EthReference(p,pk).verify(m,sig)
if __name__=='__main__':
 for p in profiles:
    if len(sys.argv)==1 or str(p.id) in sys.argv[1:]:
        test(p)

