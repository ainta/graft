"""Independent integer check of GP5's concrete bounds.
Python is outside the trusted computing base for the GP5 Lean proof.
"""
from fractions import Fraction as F
from math import prod, log2, ceil
from pathlib import Path
from dataclasses import dataclass,asdict
import json,sys,hashlib,math
import exact
from exact import TIERS,population,ELL
from evalbatch import obtain
U=1<<256
R=1<<32
def ceildiv(n,d):return (n+d-1)//d
def fixed(n):return 1+n//136
def xo(n):return ceildiv(n,136)
def bits(x):return log2(x.denominator)-log2(x.numerator)
@dataclass(frozen=True)
class Card:
    h:int;L:int;u:int;r:int;c:tuple;pos:tuple;e:int
    a:int;z:int;base:int;long:int;T:int;bits:int=162
    @property
    def geom(self):return [self.h,self.L,self.u,self.r,list(self.c),list(self.pos),self.e]
    @property
    def b(self):return self.h-self.a
    @property
    def W(self):return (self.base-1,)*(self.z-self.long)+(self.base,)*self.long
    def check(self):
        assert len(self.c)==self.L+len(self.pos) and self.L in self.pos
        assert self.bits in range(161,169) and 1<=self.u<=7 and 1<=self.L<=7 and 1<=self.r<256
        assert 1<=self.a<=self.h<=31 and 0<=self.b<=8
        assert all(0<=d<=self.L for d in self.pos)
        assert max(self.pos.count(d)+(2 if d<self.L else 1) for d in range(self.L+1))<=4
        assert 0<self.e<=sum(self.c) and len(self.c)<=16 and all(0<=c<=255 for c in self.c)
        assert 0<=self.long<=self.z<=255 and max(self.W)<=255 and min(self.W)>0
        assert 0<self.T<=sum(self.W)
    @property
    def sites(self):
        # Graft/Rank.lean. The proof domain pads all owners / sites.
        p=self
        O=2**max(p.u,p.L)
        G=2**p.h*(p.r*O*(len(p.pos)+p.L+1)*2**p.L*(max(p.c)+1)+(p.u+1)*2**p.u+p.b+1)
        return G+2**p.a*(p.z*256+1+p.a+1)
    def speeds(self):
        p=self
        t=2**p.L
        o=2**p.u
        owners=(p.r-1)*t+o
        seeds=owners*sum(1<<j for j in p.pos)
        per=2*t-1+sum(x*(2<<j) for j,x in enumerate(p.c[:p.L]))+sum(x<<j for j,x in zip(p.pos,p.c[p.L:]))
        work=owners*per+o-1+xo(seeds*21)
        leaf=sum(p.W)+xo(21*p.z)+fixed(32+21*p.z)
        deepest=11 if p.a<=16 else 20
        levels=list(range(max((p.a-deepest)%3,p.a-deepest),p.a,3))
        cache=21*sum(1<<(p.a-j) for j in levels)
        repairs=k=0
        for j in range(p.a):
            k=0 if j in levels else 2*k+1 if j else leaf
            repairs+=k
        static=(work+1)*2**p.b+xo(p.z*21)+sum(p.W)-p.T+repairs
        V=2+p.h+p.u+p.r*(1+p.L+sum(p.c[:p.L])+p.e)+p.T+fixed(32+p.z*21)
        labels=p.h+p.u+len(p.c)*p.r+p.z
        return dict(bytes=32+ceildiv(p.bits*labels,8),labels=labels,graph=work,seeds=seeds,
            verify=V,verify_hashes=V-fixed(32+p.z*21)+1,keygen=(leaf+1)*2**p.a,cache=cache,levels=levels,
            repairs=repairs,static=static,sites=p.sites)
    def audit(self,Y,grind=None,ell=ELL,tiers=TIERS):
        self.check()
        p=self
        assert Y['geom']==self.geom and Y['ell']==ell
        N=population(p.c,p.e)
        assert 0<N==Y['n']<2**32
        D=(1<<(p.h+p.u))*((1<<p.L)*N)**p.r
        W=p.W
        NW=population(W,p.T)
        DW=prod(x+1 for x in W)
        assert NW>0 and D<=U and DW<=U
        eta=F(U//DW,U)
        tw=eta*NW
        speeds=p.speeds()
        assert speeds['seeds']*21<1<<24 and p.z*21<1<<24
        # Layout. All verification calls but the WOTS leaf consume one permutation.
        assert fixed(32+21*4)==1 and fixed(32+21+40+24+4)==1
        vals={}
        minG=1
        for nb,b in tiers:
            nu=2**nb
            np=nu*(nu-1)
            pair=F(np,U)+F(np,2**152)*(F(p.sites,2**p.bits)+F(2**p.a,NW))
            guessing=F(nu,U)+F(nu,2**192)
            prefix=1+F(np,2**152)
            structure=prefix*F(2,2**p.bits)
            code=prefix*eta
            # B(q) <= B0 + q*B1 for the full permutation game. Sign requests
            # are capped by ell for one user, counted as part of q otherwise.
            kc=(1+p.sites)<<25
            sc=(1+2*R+p.sites)<<25
            vc=speeds['verify_hashes']<<25
            B0=nu*kc+vc+(ell*sc if nb==0 else 0)
            B1=1+(sc if nb else 0)
            rpm=F(B0**2+2*B0*B1+B1**2*2**b,2**509)
            fixedPart=pair+guessing+structure+code+rpm
            # GP5 Lean CoverLevels / TierBound use the UNcentered bound.
            # This needs neither a claim of independent user histories nor the
            # more aggressive centered estimate also printed by exact.py.
            row=Y['tiers'][nb]
            cover=F(row[2] if nb else row[0],Y['den'])
            room=F(1,2**b)-fixedPart
            if room<=0:raise ValueError('insufficient structural/WOTS budget')
            minG=max(minG,ceil(cover/room))
            vals[nb]=(b,pair,guessing,structure,code,rpm,cover,row[3] if nb else 0)
        if grind is None:grind=minG
        M=U//(grind*D)*D
        if M<=0:raise ValueError('challenge overflows the Keccak-256 domain')
        tau=F(M,U)
        # For a given positive grinding factor use all successive complete copies.
        assert 1<=grind and 0<M<U and 0<DW<U and 0<(U//DW)*DW<U
        tests=[]
        for nb,(b,pair,guessing,structure,code,rpm,cover,cut) in vals.items():
            total=pair+guessing+structure+code+rpm+tau*cover
            if total>=F(1,2**b):raise ValueError('failed bound')
            terms=dict(setup=pair,guess=guessing,structural=structure,wots=code,transfer=rpm,coverage=tau*cover)
            tests.append(dict(log_users=nb,target=b,cutoff=cut,coverage_bits=bits(tau*cover),
                    rate_bits=bits(total),budget_fraction=float((2**b)*total),
                    numerator=total.numerator,denominator=total.denominator,
                    terms_relative={name:float((2**b)*v) for name,v in terms.items()}))
        expected=speeds['static']+1/tau+1/tw
        failmin=int(R*min(tau,tw))
        assert failmin>=1024
        return dict(params=asdict(p),tree_bottom=p.b,word_count=N,wots_words=NW,challenge_domain=D,wots_domain=DW,
            grind=grind,message_limit=M.to_bytes(32,'big').hex(),wots_limit=((U//DW)*DW).to_bytes(32,'big').hex(),
            msg_trials=float(1/tau),wots_trials=float(1/tw),search_exponent=failmin,sign_ceil=ceil(expected),
            sign_expected=float(expected),sign_num=expected.numerator,sign_den=expected.denominator,
            public_key=40,message_bytes=40,seed=32,requests=ell,speeds=speeds,checks=tests,
            moment_order=Y['J'],computed_second=Y['m'],computed_first=Y['Q'])
def card(geom,a,z,base,j,T,width=162):
    h,L,u,r,c,pos,e=geom
    return Card(h,L,u,r,tuple(c),tuple(pos),e,a,z,base,j,T,width)
def row(name,cert):
    s=cert['speeds']
    print(name,s['bytes'],cert['sign_ceil'],s['verify'],s['keygen'],s['cache'],cert['grind'],
          *(round(q['rate_bits'],5) for q in cert['checks']),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Disable Python -O mode for certificate checks.')
    for item in json.load(open(sys.argv[1]))['profiles']:
        c=item['certificate'];p=Card(**{k:tuple(v) if type(v)==list else v for k,v in c['params'].items()})
        y=exact.job(p.geom,c['requests'],c['moment_order'],cut=c['computed_second'])
        assert item['moments']==json.loads(json.dumps(y))
        tiers=TIERS if c['requests']==ELL else [(0,159),(10,154),(20,148),(30,144),(40,140)]
        assert c['requests'] in (ELL,130687)
        z=p.audit(y,c['grind'],c['requests'],tiers)
        # Integers and rationals are the certificate. Display floats may vary by libm.
        def core(q):
            if isinstance(q,dict):return {k:core(v) for k,v in q.items() if not isinstance(v,float)}
            if isinstance(q,(list,tuple)):return [core(v) for v in q]
            return q
        assert core(z)==core(c)
        row(item['name'],z)
