"""Compute exact directed integer coverage upper bounds for GRAFT-160.
The floating-point optimizer is not a trusted input to the verifier.
"""
from pathlib import Path
import sys,math,time,json
from fractions import Fraction as F
from math import log2,prod,comb
from functools import cache
BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/'reference'))
from audit import grouped
from moments import *
from params import population
from collections import defaultdict
ELL=33_981_680
TIERS=[(0,159),(10,155),(20,151),(30,147),(40,144)]
SCALE=1<<432

def bounds(first,second,pr,tail,h,nb,D=SCALE):
    """Three valid bounds: direct sum, clipped moments after centering,
    and the low/high decomposition with the uncentered off-diagonal term.
    All inputs and outputs are integers. The returned denominator is D^2.
    """
    B=1<<h;nu=1<<nb
    m1=sum(x*y for x,y in zip(first,pr))+tail*D
    if nb==0:return m1,0,0,0,0,m1
    hi=m1;ss=0;pt=sum(pr[1:])+tail
    best=m1*nu;raw=m1*nu;k=0;ck=0
    for s in range(1,len(second)):
        hi-=first[s]*pr[s];ss+=second[s]*pr[s];pt-=pr[s]
        v=ss+second[s]*pt
        c=m1+sqrtup(up(nu*v*D*D,B))+nu*hi
        a=sqrtup(nu*(up(ss*D*D,B)+m1*m1))+nu*hi
        if c<best:best=c;k=s
        if a<raw:raw=a;ck=s
    return best,k,raw,ck,m1*nu,m1

@cache
def dist(h,ell):return law(h,ell,SCALE,236)

def cert(h,L,u,r,c,pos,e,ell=ELL,J=11,cut=None):
    n=population(c,e);t=1<<L
    p,tail=dist(h,ell)
    Q=len(p)-1
    if cut is None:cut={21:91,22:67,23:54,24:44,25:39,26:36,27:32}.get(h,Q)
    m=min(cut,Q)
    A=local_table(c,e,L,pos,min(Q,32),grouped)
    # The total number of assignments is a rigorous upper bound on
    # any local count not explicitly evaluated. Never set high counts to zero.
    for j in range(len(A),Q+1):A.append([0]+[n**(j+1)*(t-1)**(j-v) for v in range(1,j+1)])
    rows=transfer(c,e,L,pos,A,J)
    first=[0]+[list(first_sequence(s,t,n,A,1<<u,r,SCALE))[-1] for s in range(1,Q+1)]
    second=[0]+[list(sequence(s,L,n,A,rows,J,1<<u,r,SCALE))[-1] for s in range(1,m+1)]
    T={k:bounds(first,second,p,tail,h,k) for k,b in TIERS}
    return dict(geom=[h,L,u,r,list(c),list(pos),e],ell=ell,J=J,m=m,den=SCALE**2,
          tiers=T,n=n,tail=tail,Q=Q)

def job(geom,ell=ELL,J=11,cut=None):
    h,L,u,r,c,pos,e=geom
    return cert(h,L,u,r,tuple(c),tuple(pos),e,ell=ell,J=J,cut=cut)
def load(tag=''):
    models=json.load(open(BASE/f'work/{tag}all.json'))
    keep=json.load(open(BASE/f'work/{tag}keep.json'))
    def geom(i):
        h,L,u,r,k=map(int,keep[int(i)][1][:5])
        *_,e,c,pos=models[k]
        return h,L,u,r,c,pos,e
    return geom
if __name__=='__main__':
    tag=sys.argv[1]
    geom=load(tag)
    for i in sys.argv[2:]:
        s=time.monotonic()
        y=job(geom(i))
        path=BASE/'work'/f'{tag}cert{i}.json'
        path.write_text(json.dumps(y)+'\n')
        def bits(x):return round(log2(y['den'])-log2(x),4)
        print(i,geom(i),*[bits(y['tiers'][k][0]) for k,v in TIERS],y['tiers'][40][1],bits(y['tiers'][40][2]),round(time.monotonic()-s,1),flush=True)
        nwords.cache_clear()
