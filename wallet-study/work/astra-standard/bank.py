"""Two branches of a single stateless account. Arithmetic, no cryptographic claims.
Run Python 3.9+ without -O from anywhere. No third-party packages."""
import math, json
from pathlib import Path
from fractions import Fraction as F
from itertools import accumulate
from functools import lru_cache
root=Path(__file__).resolve().parents[2]
J=1<<256
def up(n,d): return -(-n//d)
def ceilroot(x): return 1+math.isqrt(x-1) if x else 0
def bits(x): return math.log2(x.denominator)-math.log2(x.numerator)
@lru_cache(None)
def counts(caps):
    v=[1]
    for x in caps:
        a=list(accumulate(v,initial=0))
        v=[a[min(k+1,len(v))]-a[max(k-x,0)] for k in range(len(v)+x)]
    return v
def code(z,base,long,T):
    caps=(base-1,)*(z-long)+(base,)*long
    D=math.prod(x+1 for x in caps)
    c=counts(caps)
    assert sum(c)==D and 0<D<J and 0<T<=sum(caps) and c[T]>=(1<<128)
    w=J//D
    cpk=1+(32+21*z)//136
    sec=up(21*z,136)
    return dict(z=z,base=base,long=long,T=T,leaf=sec+sum(caps)+cpk,
            sign=sec+sum(caps)-T,verify=1+T+cpk,trials=F(J,w*c[T]),eta=F(w,J),
            N=c[T],D=D,limit=w*D)
def coverage(h,R,levels,bits=336):
    # Exact integer reweighting of the two published 336-bit fixed-point moment vectors.
    # Eq. (max) and Appendix C of paper/GRAFT-160.tex.
    f,g=levels
    l=len(f)-1; m=len(g)-1; B=1<<h; D=1<<bits
    assert 0<m<=l<R and B*(l+2)>R
    k=64*(R-l)//B
    p=[up(D*R**s*8192**k,B**s*math.factorial(s)*8321**k) for s in range(l+1)]
    tail=up(D*R**(l+1)*B*(l+2),B**(l+1)*math.factorial(l+1)*(B*(l+2)-R))
    first=sum(x*y for x,y in zip(p,f))+tail*D
    hi=sum(x*y for x,y in zip(p[m+1:],f[m+1:]))+tail*D
    sq=sum(x*y for x,y in zip(p,g))
    return [F(first,D**2) if not j else F(ceilroot(up((1<<j)*(sq*D**2+B*first**2),B))+(1<<j)*hi,D**2)
         for j in [0,10,20,30,40]]
def graph(h,u,r,L,c,e,R,grind,levels):
    O=1<<u; t=1<<L; g=len(c)-L; owners=O+(r-1)*t
    N=counts(tuple(c))[e]; D=(1<<(h+u))*(t*N)**r
    M=(J//(grind*D))*D
    assert 0<M<J and 1<=g<=3
    work=up(21*t*g*owners,136)+O-1+owners*(2*t-1+sum(x<<(1+i) for i,x in enumerate(c[:L]))+t*sum(c[L:]))
    V=u+r*(1+L+sum(c[:L])+e)
    return dict(h=h,u=u,r=r,L=L,c=c,e=e,N=N,R=R,D=D,limit=M,work=work,
        labels=r*len(c)+u,verify=V,trials=F(J,M),grind=grind,seeds=t*g*owners,
        cover=[v*F(M,J) for v in coverage(h,R,levels)])
def branch(g,a,top,lower):
    h=g['h']; d=h-a
    assert 1<=a<h
    # WOTS-level top subtree uses a bits. No cache uses 2^d WOTS leaves.
    # One label authenticates the other bank. One more counter for top WOTS.
    labels=g['labels']+h+top['z']+lower['z']+1
    rootcost=((top['leaf']+1)<<a)-1
    fixed=1+g['work']+lower['sign']+top['sign']
    fast=fixed+g['trials']+lower['trials']+top['trials']
    sub=((lower['leaf']+1)<<d)-1
    return dict(h=h,a=a,d=d,labels=labels,wire=36+up(162*labels,8),
        rootcost=rootcost,sub=sub,fast=fast,with_upper=fast+sub,
        verify=1+g['verify']+h+top['verify']+lower['verify']+1,
        cache=(2**(a+1)-2)*21,fullcache=(2**(h+1)-2)*21,static=fixed)
def simple():
    levels=json.load((root/'lean/logs/levels.json').open())['P62']
    S=graph(15,5,24,4,[0,1,2,3,4],4,130687,8000,levels)
    A=graph(23,5,24,4,[0,1,2,3,4],4,33981680,11000,levels)
    lower=code(40,16,23,243)
    top=code(40,16,23,243)
    return S,A,top,lower
def show():
    S,A,top,lower=simple()
    print('Graph',S['work'],'code',top['leaf'],round(float(top['trials']),1))
    print('Conservative coverage after filtering, in bits',[[round(bits(x),3) for x in g['cover']] for g in (S,A)])
    for s,a in [(7,7),(8,8),(9,9),(10,10),(9,10),(10,11)]:
        b,c=branch(S,s,top,lower),branch(A,a,top,lower)
        kg=b['rootcost']+c['rootcost']+2
        print('bank bits',s,a,'KeyGen',kg,'cache B',b['cache']+c['cache']+42)
        for name,q in [('ordinary',b),('automated',c)]:
            print('%-11s'%name, 'sig B',q['wire'],'V',q['verify'],'seed-only',math.ceil(kg+q['with_upper']),
                'one-path-cached',math.ceil(q['with_upper']),'all-cached',math.ceil(q['fast']))
if __name__=='__main__':show()
