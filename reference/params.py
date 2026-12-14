"""Public parameters and exact costs of the limited-use revision.

Run with --emit to regenerate the C++ constants. Python 3.10+, no dependencies.
All wire lengths are bytes. In-memory labels have six zero low bits.
"""
from dataclasses import dataclass
from functools import cached_property
from fractions import Fraction as F
from pathlib import Path
from math import prod, ceil
from itertools import accumulate
import json,sys
N=17
BITS=130
J=2**32
K=2**384
U=2**256
ELL=2**24
USERS=2**40
def shake(x):return (x+135)//136
def fixed(x):return x//136+1
def population(caps,e):
    v=[1]
    for c in caps:
        p=list(accumulate(v,initial=0))
        v=[p[min(i+1,len(v))]-p[max(0,i-c)] for i in range(min(len(v)+c,e+1))]
    return v[e] if e<len(v) else 0

def words(c,e):
    if not c:
        if not e:yield ()
        return
    for i in range(max(0,e-sum(c[1:])),min(c[0],e)+1):
        for w in words(c[1:],e-i):yield (i,)+w

@dataclass(frozen=True)
class Profile:
    id:int
    name:str
    a:int
    b:int
    L:int
    u:int
    r:int
    c:tuple
    pos:tuple
    e:int
    g:int
    z:int
    base:int
    long:int
    T:int
    strength:int=128
    @property
    def bits(self):return 130 if self.strength==128 else 146
    @property
    def n(self):return (self.bits+7)//8
    @property
    def stride(self):return 2 if self.n==17 else 3

    def __post_init__(self):
        assert self.L in self.pos and self.L+len(self.pos)==len(self.c)
        assert all(0<=d<=self.L for d in self.pos)
        assert max(self.pos.count(d) for d in range(self.L))<=3 and self.pos.count(self.L)<=4
        assert 0<self.id<256 and 0<=self.b<=8 and self.a>=2 and self.h<=31
        assert 1<=self.L<=7 and 1<=self.u<=7 and self.z<=255
        assert len(self.c)<=16 and self.r<256 and 0<=self.long<=self.z
        assert 0<self.T<=sum(self.W) and all(0<=v<=255 for v in self.c+self.W)
        assert 0<self.M<K and 0<self.A<U
    @property
    def h(self):return self.a+self.b
    @property
    def O(self):return 1<<self.u
    @property
    def t(self):return 1<<self.L
    @property
    def m(self):return len(self.c)
    @cached_property
    def W(self):return (self.base-1,)*(self.z-self.long)+(self.base,)*self.long
    @cached_property
    def N(self):return population(self.c,self.e)
    @cached_property
    def NW(self):return population(self.W,self.T)
    @cached_property
    def DW(self):return prod(1+x for x in self.W)
    @cached_property
    def D(self):return 2**(self.h+self.u)*(self.N*self.t)**self.r
    @cached_property
    def A(self):return U//self.DW*self.DW
    @cached_property
    def M(self):return K//(self.g*self.D)*self.D
    @property
    def tau(self):return F(self.M,K)
    @property
    def tw(self):return F((U//self.DW)*self.NW,U)
    @property
    def eta(self):return F(U//self.DW,U)
    @property
    def owners(self):return self.O+self.t*(self.r-1)
    @property
    def guards(self):return self.owners*sum(1<<d for d in self.pos)
    @property
    def graph(self):
        w=2*self.t-1+sum(x*(2<<i) for i,x in enumerate(self.c[:self.L]))
        w+=sum((1<<j)*x for j,x in zip(self.pos,self.c[self.L:]))
        return self.O-1+self.owners*w+shake(self.guards*self.n)
    @property
    def leaf(self):return sum(self.W)+shake(self.z*self.n)+fixed(32+self.z*self.n)
    @property
    def keygen(self):return (self.leaf+1)<<self.a
    @property
    def levels(self):return tuple(range(max((self.a-20)%self.stride,self.a-20),self.a,self.stride))
    @property
    def cache(self):return self.n*sum(1<<(self.a-i) for i in self.levels)
    @property
    def repairs(self):
        def cost(j):
            if j in self.levels:return 0
            return self.leaf if j==0 else 1+2*cost(j-1)
        return sum(cost(j) for j in range(self.a))
    @property
    def static(self):
        return (2+((self.graph+1)<<self.b)-1+shake(self.z*self.n)+sum(self.W)-self.T+self.repairs)
    @property
    def sign(self):return self.static+1/self.tau+1/self.tw
    @property
    def verify(self):
        return 3+self.h+self.u+self.r*(1+self.L+sum(self.c[:self.L])+self.e)+self.T+fixed(32+self.z*self.n)
    @property
    def size(self):return 32+(self.labels*self.bits+7)//8
    @property
    def labels(self):return self.h+self.u+self.r*self.m+self.z
    @property
    def positions(self):return ((self.graph+self.guards+1)<<self.h)+((self.leaf+self.z+1)<<self.a)
    def summary(self):
        return dict(id=self.id,name=self.name,bits=self.bits,strength=self.strength,h=self.h,graph=self.graph,guards=self.guards,
              n=self.N,W=self.W,z=self.z,size=self.size,labels=self.labels,NW=self.NW,D=self.D,DW=self.DW,
              th=self.M.to_bytes(48,'big').hex(),tw=self.A.to_bytes(32,'big').hex(),
              keygen=self.keygen,cache=self.cache,leaf=self.leaf,repairs=self.repairs,
              verify=self.verify,static=self.static,mean=float(self.sign),
              trials=float(1/self.tau),wots=float(1/self.tw),positions=self.positions)

PROFILES=(
 Profile(9,"Swift",21,0,5,4,15,(1,2,2,3,3,5),(5,),7,12288,31,18,0,191),
 Profile(10,"Compact",21,1,5,4,13,(3,4,5,5,6,8),(5,),12,20480,31,18,0,191),
 Profile(11,"Short",21,2,5,5,12,(3,4,5,6,6,8),(5,),12,36864,21,70,14,538),
 Profile(12,"Verify",22,0,6,5,10,(0,0,0,1,1,1,4,4,4,4),(5,5,6,6),6,20480,55,5,5,82),
 Profile(13,"Rapid",22,0,4,4,22,(1,2,2,2,3),(4,),4,2048,31,18,0,191),
 Profile(14,"Strong",21,2,5,5,14,(3,4,4,4,5,7),(5,),10,16384,36,16,3,193,143),
)
def header(profiles=PROFILES):
    def cpp(v):
        if isinstance(v,(tuple,list,bytes)):
            return '{'+','.join(map(cpp,v))+'}'
        if isinstance(v,str):return json.dumps(v)
        return str(v)
    def entries(n):return [cpp([p.id,p.name,p.a,p.b,p.L,p.u,p.r,p.c,p.pos,p.e,p.W,p.T,p.N,p.size,p.guards,
         p.M.to_bytes(48,'big'),p.A.to_bytes(32,'big'),p.cache,p.keygen,p.static,p.verify]) for p in profiles if p.n==n]
    return '// Generated by fast/params.py --emit.\nconst std::vector<Parameters> profiles={\n    #if GS_WIDE\n    '+',\n    '.join(entries(19))+'\n#else\n    '+',\n    '.join(entries(17))+'\n#endif\n};\n'

if __name__=='__main__':
    if '--emit' in sys.argv:
        Path(__file__).with_name('params.inc').write_text(header())
    for p in PROFILES:
        print(p.name,p.size,p.N,p.keygen,p.graph,p.cache,p.verify,ceil(p.sign),float(1/p.tw),
            p.D.bit_length(),p.DW.bit_length(),p.NW.bit_length(),p.positions.bit_length())

