from pathlib import Path
import sys,json
from Crypto.Hash import keccak
HERE=Path(__file__).resolve().parent
OP=dict(ADD=1,MUL=2,SUB=3,DIV=4,MOD=6,LT=16,GT=17,EQ=20,ISZERO=21,AND=22,OR=23,XOR=24,
        BYTE=26,SHL=27,SHR=28,HASH=32,CALLDATALOAD=53,CALLDATASIZE=54,CODECOPY=57,
        POP=80,MLOAD=81,MSTORE=82,MSTORE8=83,JUMP=86,JUMPI=87,DEST=91,RETURN=243)
for i in range(1,17): OP['DUP'+str(i)]=127+i;OP['SWAP'+str(i)]=143+i
NAME=b'verify(bytes32,bytes32,bytes32,bytes32,bytes)'
SELECTOR=int.from_bytes(keccak.new(data=NAME,digest_bits=256).digest()[:4],'big')
# Hash scratch starts at 0. Digest records and WOTS digits have disjoint lifetimes.
SIG=196
JSTRIDE=13
class Asm:
    def __init__(self):
        self.b=bytearray()
        self.symbol={}
        self.refs=[]
        self.seq=0
    def push(self,n,width=None):
        assert isinstance(n,int) and 0<=n<2**256
        if width is None:width=(n.bit_length()+7)//8
        self.b.append(0x5f+width)
        self.b.extend(n.to_bytes(width,'big'))
    def __call__(self,*args):
        for a in args:
            if isinstance(a,int):self.push(a)
            elif isinstance(a,str):
                if a[0]=='@':
                    self.refs.append((len(self.b)+1,a[1:]))
                    self.push(0,2)
                else:
                    self.b.extend(OP[x] for x in a.split())
            else:raise TypeError(a)
    def mark(self,name,dest=False):
        assert name not in self.symbol
        self.symbol[name]=len(self.b)
        if dest:self('DEST')
    def fresh(self):
        self.seq+=1
        return 'ret'+str(self.seq)
    def done(self):
        for pc,name in self.refs:self.b[pc:pc+2]=self.symbol[name].to_bytes(2,'big')
        assert len(self.b)<=24576,len(self.b)
        return bytes(self.b)
    def need(self):self('ISZERO','@reject','JUMPI')
    def reject_if(self):self('@reject','JUMPI')
    def set8(self,idx,value):self(value,idx,'MSTORE8')
    def digest(self,n,ptr=0):self(n,ptr,'HASH')

