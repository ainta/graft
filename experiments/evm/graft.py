"""Exact 146-bit GRAFT v2 on Cancun. 36-byte messages and empty context."""
from shake import *
sys.path.insert(0,str(HERE.parent/'research'))
from gp3 import *
from params import words
from execute import run,calldata,b32
BIT=146
DROP=256-BIT
class Verifier(Asm):
 def __init__(self,p):
    super().__init__()
    self.p=p
    self.sig=SIG
    assert p.bits==BIT and p.n==19 and p.D<2**256 and p.DW<2**256
    self.routines=set()
    self.cursor=0
    self.pfx=1344
    self.idx=self.pfx+32
    self.rec=self.idx+96
    self.table=2208
    self.span=max(p.c).bit_length()
    self.width=(p.m*self.span+7)//8
    self.all_words=list(words(p.c,p.e))
    assert len(self.all_words)==p.N and self.rec+32*p.r<self.table and p.L<=7
    assert 160+19*p.z+13<=self.pfx
 def cd(self):
    x=self.cursor;self.cursor+=1;return x
 def raw(self,j):
    i=j*BIT
    self(self.sig+32+i//8,'CALLDATALOAD')
    if i%8:self(i%8,'SHL')
    self.truncate()
 def truncate(self):self(DROP,'SHR',DROP,'SHL')
 def digest(self,n,ptr=0):
    super().digest(n,ptr)
    if n!=55:self.truncate()
 def check_threshold(self,t):
    if t<U:
        self('DUP1',t,'SWAP1 LT');self.need()
 def header(self,role,layer=0,y=0):
    self(self.pfx,'MLOAD',(role<<80)+(layer<<40)+(y<<32),'OR',self.idx,'MLOAD',48,'SHL OR',0,'MSTORE')
 def prologue(self):
    p=self.p
    self('CALLDATASIZE',SIG+p.size+(-p.size%32),'EQ');self.need()
    self(0,'CALLDATALOAD',224,'SHR',SELECTOR,'EQ');self.need()
    for pos,num in [(132,160),(164,p.size)]:
        self(pos,'CALLDATALOAD',num,'EQ');self.need()
    for pos,n in [(4,136),(36,146),(100,32)]:
        self(pos,'CALLDATALOAD',(1<<(256-n))-1,'AND');self.reject_if()
    if (-p.size)%32:
        self(SIG+p.size,'CALLDATALOAD');self.reject_if()
    if -p.labels*BIT%8:
        self(SIG+p.size-32,'CALLDATALOAD',(1<<(-p.labels*BIT%8))-1,'AND');self.reject_if()
    self.route()
 def route(self):
    p=self.p
    self.challenge()
    self('DUP1',(1<<p.h)-1,'AND',self.idx,'MSTORE',p.h,'SHR')
    self('DUP1',(1<<p.u)-1,'AND',self.rec-33,'MSTORE8',p.u,'SHR')
    table=self.table+(1-p.N*self.width)%32
    self(p.N*self.width,'@table',table,'CODECOPY')
    for l in range(p.r):
        ptr=self.rec+32*l
        self('DUP1',(1<<p.L)-1,'AND',ptr-1,'MSTORE8',p.L,'SHR')
        self(p.N,'DUP2 MOD',self.width,'MUL',table,'ADD MLOAD',ptr,'MSTORE')
        if l+1!=p.r:self(p.N,'SWAP1 DIV')
        else:self('POP')
    self.header(0)
 def prefix(self):
    return int.from_bytes(b'GP\x02'+bytes([self.p.id]),'big')<<224
 def challenge(self):
    p=self.p
    self(self.prefix()+(4<<80),0,'MSTORE')
    self(36,68,34,'CALLDATACOPY')
    self.set8(70,31);self.set8(135,128)
    one(self)
    self(48,0,51,'MCOPY')
    self(4,'CALLDATALOAD',32,'SHR',self.prefix(),'OR')
    self('DUP1',self.pfx,'MSTORE',3<<80,'OR',0,'MSTORE')
    self(19,36,32,'CALLDATACOPY')
    self(28,SIG,99,'CALLDATACOPY')
    self.set8(127,31)
    self(128,192,'SHL',128,'MSTORE')
    one(self)
    hi,lo=divmod(p.M,2**128)
    self(hi,0,'MLOAD LT',hi,0,'MLOAD EQ',lo,32,'MLOAD',128,'SHR LT AND OR')
    self.need()
    self(p.D,'DUP1',2**128,0,'MLOAD MULMOD',32,'MLOAD',128,'SHR ADDMOD')
 def walk(self,cap,cd,digit=None,at=None):
    if cap==0:self.raw(cd);return
    self.routines.add(cap)
    ret=self.fresh()
    self('@'+ret)
    self.raw(cd)
    if at is None:
        self('DUP'+str(digit[0]),256-(digit[1]+1)*self.span,'SHR',(1<<self.span)-1,'AND')
    else:self(at,'MLOAD',0,'BYTE')
    self(19,'MUL','@end'+str(cap),'SUB JUMP')
    self.mark(ret,True)
 def suffixes(self):
    for cap in sorted(self.routines):
        self.mark("full"+str(cap))
        for i in range(cap):
            start=len(self.b)
            self('DEST',32,'MSTORE')
            self.push(i,1)
            self(31,'MSTORE8')
            self.digest(51)
            assert len(self.b)-start==19,(len(self.b)-start,cap)
        self.mark('end'+str(cap),True)
        self('SWAP1 JUMP')
 def swap_order(self):
    keep=self.fresh()
    self(1,'AND','@'+keep,'JUMPI SWAP1')
    self.mark(keep,True)

 def graph(self):
     p=self.p;t=1<<p.L;start=self.cursor
     self.cursor+=p.m*p.r
     self(0)
     for l in reversed(range(p.r)):
         self.mark('layer'+str(l))
         ptr=self.rec+32*l
         self.set8(26,l)
         self(ptr-33,'MLOAD',0,'BYTE',27,'MSTORE8')
         # node, word, successor. The heap node on stack stays a leaf.
         self(ptr,'MLOAD',ptr-1,'MLOAD',0,'BYTE',t,'ADD SWAP2')
         def node(stack_depth,shift,sibling=False):
             self('DUP'+str(stack_depth))
             if shift:self(shift,'SHR')
             if sibling:self(1,'XOR')
         def ad(stack_depth,shift,sibling=False):
             node(stack_depth,shift,sibling);self(29,'MSTORE8')
         def gp(j):return start+l*len(p.c)+j
         for d in reversed(range(p.L+1)):
             payload=1 if d==p.L else 2
             if d!=p.L:
                 # node word child -> node word right left
                 c=p.c[d]
                 shift=p.L-d-1
                 if c:
                     self.set8(21,12)
                     ad(3,shift)
                     if c>=2 and self.p.id==14:
                         ret=self.fresh()
                         self('@'+ret,'SWAP1','@full'+str(c),'JUMP')
                         self.mark(ret,True)
                     else:
                         for i in range(c):
                             self(32,'MSTORE');self.set8(31,i);self.digest(51)
                     ad(3,shift,True)
                 self.walk(c,gp(d),digit=(4,d))
                 node(4,shift)
                 self.swap_order()
             ad(payload+2,p.L-d)
             guards=[j for j,k in enumerate(p.pos,p.L) if k==d]
             if guards:
                 self.set8(21,11)
                 for i,j in enumerate(guards):
                     self.set8(30,j)
                     self.walk(p.c[j],gp(j),digit=(3+payload+i,j))
                 self.set8(30,0)
             # Store in ascending byte order because MSTORE may overwrite
             # the first 13 bytes of the next label.
             offset=32
             if len(guards)==1:
                 self(offset,'MSTORE');offset+=19
             elif guards:
                 for i in reversed(range(1,len(guards)+1)):
                     self('DUP'+str(i),offset,'MSTORE');offset+=19
                 for _ in guards:self('POP')
             if d==p.L and l==p.r-1:self('POP')
             else:
                 for _ in range(payload):
                     self(offset,'MSTORE');offset+=19
             self.set8(21,13)
             self.set8(31,0)
             self.digest(offset)
         self('SWAP2 POP POP')
     self.mark('owners')
     self.header(14)
     self(self.rec-33,'MLOAD',0,'BYTE',1<<p.u,'ADD SWAP1')
     for _ in range(p.u):
         self.raw(self.cd());self('DUP3');self.swap_order()
         self(32,'MSTORE',51,'MSTORE',1,'SHR DUP1',29,'MSTORE8')
         self.digest(70)
     self('SWAP1 POP')
 def path(self,layer,h):
    for level in range(1,h+1):
        self.raw(self.cd())
        self(self.idx,'MLOAD')
        self('DUP1',1,'SHR',self.idx,'MSTORE')
        self.swap_order()
        self(32,'MSTORE',51,'MSTORE')
        self.header(24,layer,level)
        self.digest(70)
 def wots(self):
    p=self.p
    self.mark('wots')
    self.header(23)
    self(32,'MSTORE',self.sig+28,'CALLDATALOAD',51,'MSTORE',0)
    self.digest(55)
    self.check_threshold(p.A)
    for i,c in enumerate(p.W):
        self(c+1,'DUP2 MOD DUP1',self.rec+i,'MSTORE8 SWAP1 SWAP2 ADD SWAP1')
        if i+1<p.z:self(c+1,'SWAP1 DIV')
    self('POP',p.T,'EQ');self.need()
    self.header(21)
    for i,c in enumerate(p.W):
        self.set8(27,i)
        self.walk(c,self.cd(),at=self.rec+i)
        self(160+19*i,'MSTORE')
    self.header(22)
    self(0,'MLOAD',128,'MSTORE')
    self.digest(32+19*p.z,128)
 def finish(self):
    self(36,'CALLDATALOAD EQ',0,'MSTORE',32,0,'RETURN')
    self.mark('reject',True)
    self(0,0,'MSTORE',32,0,'RETURN')
 def build(self):
    p=self.p
    self.prologue()
    self.graph()
    self.path(1,p.b)
    self.wots()
    self.path(0,p.a)
    assert self.cursor==p.labels
    self.finish()
    self.suffixes()
    if not getattr(p,"eth",False):emit(self)
    self.mark('table')
    for dig in self.all_words:
        v=sum(x<<(self.width*8-self.span*(i+1)) for i,x in enumerate(dig))
        self.b.extend(v.to_bytes(self.width,'big'))
    return self.done()
