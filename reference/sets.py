from params import *
from dataclasses import replace
@dataclass(frozen=True)
class Eth(Profile):
    @property
    def M(self):return U//(self.g*self.D)*self.D
    @property
    def tau(self):return F(self.M,U)
    @property
    def verify(self):return super().verify-1
    @property
    def static(self):return super().static-1
    @property
    def eth(self):return True
@dataclass(frozen=True)
class Long(Eth):
    lower:tuple=(9,9,10,10)
    extra:tuple=()
    @cached_property
    def tiers(self):
        if not self.extra:return (self,)*self.depth
        return tuple(replace(self,z=z,base=base,long=j,T=T,extra=()) for z,base,j,T in self.extra)+(self,)
    @property
    def h(self):return self.a+self.b+sum(self.lower)
    @property
    def layer_sizes(self):return self.lower+(self.a,)
    @property
    def depth(self):return len(self.layer_sizes)
    @property
    def head(self):return 28+4*self.depth
    @property
    def labels(self):return self.h+self.u+self.m*self.r+sum(t.z for t in self.tiers)
    @property
    def size(self):return self.head+ceil(self.labels*self.bits/8)
    @property
    def leaf(self):return sum(self.W)+ceil(self.z*self.n/136)+1+(40+self.z*self.n)//136
    @property
    def verify(self):return 1+self.h+self.u+self.r*(1+self.L+sum(self.c[:self.L])+self.e)+sum(2+t.T+(40+t.z*t.n)//136 for t in self.tiers)
    @property
    def static(self):
        bottom=sum(((t.leaf+1)<<i)-1 for i,t in zip(self.lower,self.tiers))
        return 1+((self.graph+1)<<self.b)-1+bottom+self.repairs+sum(ceil(t.z*t.n/136)+sum(t.W)-t.T for t in self.tiers)
    @property
    def sign(self):return self.static+1/self.tau+sum(1/t.tw for t in self.tiers)
    @property
    def positions(self):
        s=(self.graph+self.guards+1)<<self.h
        rem=self.h-self.b
        for ht,t in zip(self.layer_sizes,self.tiers):
            s+=(t.leaf+t.z+1)<<rem
            rem-=ht
        return s
    @property
    def keys(self):
        return sum(1<<(self.h-self.b-sum(self.lower[:j])) for j in range(self.depth))
    def __post_init__(self):
        assert 51<=self.h<=64 and self.g*self.D<U and 0<self.A<=U and self.NW>0
        assert self.L in self.pos and self.m==self.L+len(self.pos) and len(self.W)==self.z
        assert not self.extra or len(self.extra)==len(self.lower)
        assert self.T<=sum(self.W) and self.b>=0 and self.h-self.b-sum(self.layer_sizes)==0
        assert self.keygen<2**33 and self.z<=64 and 0<min(self.W) and max(self.W)<=65535
profiles=[
Eth(id=17, name='Short143', a=21, b=3, L=5, u=3, r=13, c=(2, 2, 3, 3, 3, 5), pos=(5,), e=7, g=100352, z=28, base=35, long=10, T=309, strength=143),
Eth(id=20, name='Steady', a=22, b=0, L=5, u=5, r=16, c=(1, 2, 2, 2, 2, 3), pos=(5,), e=5, g=544, z=39, base=12, long=37, T=182, strength=143),
Eth(id=15, name='V1', a=22, b=1, L=6, u=5, r=10, c=(0, 1, 1, 1, 1, 1, 4, 4, 4), pos=(6, 6, 6), e=6, g=106496, z=44, base=9, long=30, T=126, strength=143),
Eth(id=18, name='Swift143', a=22, b=0, L=5, u=3, r=16, c=(1, 2, 2, 2, 2, 3), pos=(5,), e=5, g=7168, z=41, base=11, long=18, T=153, strength=143),
Eth(id=21, name='Steady21', a=21, b=1, L=5, u=5, r=16, c=(1, 2, 2, 2, 2, 3), pos=(5,), e=5, g=544, z=39, base=12, long=37, T=182, strength=143),
Eth(id=16, name='V2', a=22, b=0, L=6, u=7, r=10, c=(0, 1, 1, 1, 1, 1, 4, 4, 4), pos=(6, 6, 6), e=6, g=122880, z=43, base=10, long=9, T=130, strength=143),
Eth(id=19, name='V3', a=22, b=0, L=6, u=6, r=11, c=(1, 1, 1, 1, 1, 1, 4, 4), pos=(5, 6), e=5, g=143360, z=46, base=8, long=36, T=114, strength=143),
Profile(id=11, name='Short', a=21, b=2, L=5, u=5, r=12, c=(3, 4, 5, 6, 6, 8), pos=(5,), e=12, g=36864, z=21, base=70, long=14, T=538, strength=128),
Profile(id=10, name='Compact', a=21, b=1, L=5, u=4, r=13, c=(3, 4, 5, 5, 6, 8), pos=(5,), e=12, g=20480, z=31, base=18, long=0, T=191, strength=128),
Profile(id=9, name='Swift', a=21, b=0, L=5, u=4, r=15, c=(1, 2, 2, 3, 3, 5), pos=(5,), e=7, g=12288, z=31, base=18, long=0, T=191, strength=128),
Profile(id=12, name='Verify', a=22, b=0, L=6, u=5, r=10, c=(0, 0, 0, 1, 1, 1, 4, 4, 4, 4), pos=(5, 5, 6, 6), e=6, g=20480, z=55, base=5, long=5, T=82, strength=128),
Profile(id=14, name='Strong', a=21, b=2, L=5, u=5, r=14, c=(3, 4, 4, 4, 5, 7), pos=(5,), e=10, g=16384, z=36, base=16, long=3, T=193, strength=143),
Long(id=41, name='64-Short', a=21, b=0, L=6, u=5, r=9, c=(4, 4, 4, 5, 5, 5, 5), pos=(6,), e=13, g=12288, z=20, base=90, long=11, T=710, strength=128, lower=(8, 8, 8, 8, 8), extra=((19, 114, 14, 871), (19, 114, 14, 871), (19, 114, 14, 871), (18, 149, 6, 1102), (18, 149, 6, 1102))),
Long(id=36, name='64-Swift', a=20, b=1, L=5, u=4, r=14, c=(1, 1, 2, 2, 2, 2), pos=(5,), e=4, g=1280, z=23, base=50, long=7, T=441, strength=128, lower=(8, 8, 8, 8, 8), extra=((29, 22, 11, 235), (29, 22, 11, 235), (29, 22, 11, 235), (29, 22, 11, 235), (29, 22, 11, 235))),
Long(id=37, name='64-Verify', a=23, b=2, L=5, u=5, r=15, c=(1, 1, 2, 2, 2, 2), pos=(5,), e=4, g=1792, z=50, base=6, long=4, T=90, strength=128, lower=(11, 12, 12), extra=((46, 7, 5, 99), (51, 5, 45, 88), (51, 5, 45, 88)))
]
