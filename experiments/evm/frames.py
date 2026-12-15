"""An EIP-8141-style pure contract checker. Its input is the resolved claim
and its proof. It REVERTs on rejection because succeeding with 0 is acceptance.
No account state, storage reads, calls, or network operations.
"""
from ethereum import *
from graft import OP,DROP
from execute import VM,DEST
from Crypto.Hash import keccak
from pathlib import Path
import csv,statistics as st
import rlp
OP.update(REVERT=253,STOP=0)
def H(x):return keccak.new(digest_bits=256,data=x).digest()
class Frame(Contract):
 def __init__(self,p):
    super().__init__(p)
    self.sig=100
 def prologue(self):
    p=self.p
    self('CALLDATASIZE',100+p.size,'EQ');self.need()
    # pk bytes 64:100, 17-byte domain, 19-byte root with 6 zero bits.
    self(68,'CALLDATALOAD',63,'AND');self.reject_if()
    if -p.labels*146%8:
        self(68+p.size,'CALLDATALOAD',(1<<(-p.labels*146%8))-1,'AND');self.reject_if()
    self(36,64,0,'CALLDATACOPY')
    self(36,0,'HASH',0,'CALLDATALOAD EQ');self.need()
    self.route()
 def challenge(self):
    self(64,'CALLDATALOAD',120,'SHR',88,'SHL',self.prefix(),'OR')
    self('DUP1',self.pfx,'MSTORE',3<<80,'OR',0,'MSTORE')
    self(81,'CALLDATALOAD',32,'MSTORE')
    self(32,'CALLDATALOAD',51,'MSTORE')
    self(100,'CALLDATALOAD',87,'MSTORE')
    self(115,0,'HASH');self.check_threshold(self.p.M)
 def finish(self):
    self(DROP,'SHR',81,'CALLDATALOAD',DROP,'SHR EQ');self.need()
    self('STOP')
    self.mark('reject',True)
    self(0,0,'REVERT')
def call(code,data,accept=True):
 call=VM.execute_bytecode(origin=b'\x22'*20,gas_price=0,gas=1000000,to=DEST,
            sender=b'\x22'*20,value=0,data=data,code=code,code_address=DEST)
 if accept:
    assert not call.is_error and call.output==b'', (str(call._error) if call.is_error else "unexpected output")
 else:
    from eth.exceptions import Revert
    assert call.is_error and isinstance(call._error,Revert)
 return call.get_gas_used()
def frame_test(p,path,n=64):
 contract=Frame(p)
 code=contract.build()
 (HERE/('F'+p.name+'.hex')).write_text(code.hex()+'\n')
 rows=[]
 with open(path,'rb') as f:
  for i in range(n):
    v=f.read(72+p.size);pk,m,sig=v[:36],v[36:72],v[72:]
    assert len(sig)==p.size and m[-4:]==bytes(4)
    assert EthReference(p,pk).verify(m,sig)
    data=H(pk)+m[:32]+pk+sig
    gas=call(code,data)
    if i==0:
     for j in (0,32,64,81,99,100,128,len(data)-1):
        b=bytearray(data);b[j]^=1;call(code,bytes(b),False)
     call(code,data[:-1],False);call(code,data+b'\0',False)
    # 3 gas per left direction in the graph and in its paths.
    ref=EthReference(p,pk);a=ref.A(3)+ref.root+m+sig[:28]
    idx,owners,_=ref.decode(H(a))
    ones=idx.bit_count()+sum(x.bit_count() for x in owners)
    dirs=p.r*p.L+p.h+p.u
    edgebase=gas-3*(dirs-ones)
    rows.append(dict(scheme=p.name,sample=i,code_bytes=len(code),frame_data=len(data),proof=len(pk+sig),gas=gas,all_right=edgebase,all_left=edgebase+3*dirs))
 assert len(set(r['all_right'] for r in rows))==1
 with (here/'data/eth'/('frame_'+p.name+'.csv')).open('w') as f:
    w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
 print(p.name,n,len(code),rows[0]['proof'],round(st.fmean(r['gas'] for r in rows)),rows[0]['all_left'],flush=True)
if __name__=='__main__':
 for p in profiles:
    if len(sys.argv)==1 or str(p.id) in sys.argv[1:]:
        path=here/'data/eth/batches'/(str(p.id)+'.bin.frame')
        if path.exists():frame_test(p,path)
        else:(HERE/('F'+p.name+'.hex')).write_text(Frame(p).build().hex()+'\n')

