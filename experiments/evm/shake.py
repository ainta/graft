"""Single rate block of SHAKE256 on Cancun. No precompile or off-chain shortcut.
Input bytes [0,136) already include suffix and final 0x80. Output bytes [0,48).
All external scratch is in the 0x1000..0x1800 area and the caller can reuse it.
"""
from asm import *
OP.update(NOT=25,MULMOD=9,ADDMOD=8,MCOPY=94,SWAP16=159)
RC=[
 0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,
 0x000000000000808b,0x0000000080000001,0x8000000080008081,0x8000000000008009,
 0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,
 0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
 0x8000000000008002,0x8000000000000080,0x000000000000800a,0x800000008000000a,
 0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]
RHO=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
A=4096
B=A+25*32
CR=B+25*32
MASK=2**64-1
def dup(i):
 assert 1<=i<=16
 return 'DUP'+str(i)
def rotate(s,k,off):
 if not k:return
 s('DUP1',64-k,'SHR SWAP1',k,'SHL',dup(off+1),'AND OR')
def reverse64(s):
 # All four lanes in parallel. Input and output have the same lane order.
 for i in (8,16,32):
  w=(2**256-1)//((1<<i)+1)
  s(w,'DUP1 DUP3 AND',i,'SHL SWAP2',i,'SHR AND OR')
def invert(s):
 # Used as a subroutine to save 6 copies of the bit-permutation masks.
 ret=s.fresh()
 s('@'+ret,'@inverse','JUMP')
 s.mark(ret,True)
def one(s):
 ret=s.fresh()
 s('@'+ret,'@shake','JUMP')
 s.mark(ret,True)
def emit(s):
 s.mark('inverse',True)
 s('SWAP1')
 reverse64(s)
 s('SWAP1 JUMP')
 s.mark('shake',True)
 for i in range(0,136,32):
  s(i,'MLOAD');invert(s)
  for k in range(min(4,17-i//8)):
   if k!=3 and i<128:s('DUP1')
   if k!=3:s(192-k*64,'SHR')
   if k:s(MASK,'AND')
   s(A+32*(i//8+k),'MSTORE')
 s(8*32,'CALLDATASIZE',A+17*32,'CALLDATACOPY')
 s(192,'@rc',CR,'CODECOPY')
 s(CR,MASK)
 s.mark('round',True)
 # Stack = return, iota pointer, 64-bit mask, C[0..4]
 for x in range(5):
  for y in range(5):
   s(A+32*(x+y*5),'MLOAD')
   if y:s('XOR')
 # Compute D and save in the front of the caller's input scratch.
 for x in range(5):
  s(dup(5-(x+1)%5))
  rotate(s,1,7)
  s(dup(6-(x+4)%5),'XOR',32*x,'MSTORE')
 s('POP POP POP POP POP')
 for x in range(5):s(32*x,'MLOAD')
 for y in range(5):
  for x in range(5):
   # Inverse of rho/pi, indexed by the destination.
   i=((3*(y-3*x))%5)+5*x
   assert i//5+5*((2*(i%5)+3*(i//5))%5)==5*y+x
   s(A+32*i,'MLOAD',dup(6+x-i%5),'XOR')
   rotate(s,RHO[i],7+x)
  for x in range(5):
   s(dup(5-(x+1)%5),'NOT',dup(6-(x+2)%5),'AND',dup(6-x),'XOR')
   if x+y==0:s('DUP13 MLOAD',192,'SHR XOR')
   s(B+32*(x+5*y),'MSTORE')
  s('POP POP POP POP POP')
 s('POP POP POP POP POP')
 s(800,B,A,'MCOPY')
 s('SWAP1',8,'ADD SWAP1',CR+192,'DUP3 LT','@round','JUMPI')
 s('POP POP')
 for j in [0,4]:
  for i in range(4):
   s(A+32*(j+i),'MLOAD')
   if i<3:s(192-i*64,'SHL')
   if i:s('OR')
  invert(s)
  s(j*8,'MSTORE')
 s('JUMP')
 s.mark('rc')
 for v in RC:s.b.extend(v.to_bytes(8,'big'))
OP.update(CALLDATACOPY=55)
if __name__=='__main__':
 from execute import run
 import hashlib
 s=Asm()
 s(136,0,0,'CALLDATACOPY')
 one(s)
 s(48,0,'RETURN')
 emit(s)
 code=s.done()
 print(len(code))
 for n in [0,1,20,70,127,134,135]:
  data=bytes(range(n))
  pad=bytearray(data.ljust(136,b'\x00'));pad[n]=31;pad[-1]|=128
  result,gas=run(code,bytes(pad))
  print(n,gas,result==hashlib.shake_256(data).digest(48))
  assert result==hashlib.shake_256(data).digest(48),result.hex()

