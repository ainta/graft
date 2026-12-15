"""Scout proof-compatible rate constants with the same discretization as the Lean kernel checks."""
from pathlib import Path
from math import log2
import sys,json
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'lean/scripts'))
from levels import D,ceil,root as sqrtup,count,compress,single,pair,tables,factorial
from functools import lru_cache
from fractions import Fraction as F
@lru_cache(None)
def local(c,e,l):
    A=tables(c,e,l)
    return A,compress(A,l)

def propose(p,R=33981680,mMax=None,dump=False):
    h=p['h']; c=tuple(p['c']); e=p['e']; l=p['L']; u=p['u']; r=p['r']
    assert all(j==l for j in p['pos'])
    t=1<<l
    O=1<<u
    A,rows=local(c,e,l)
    n=count(c,e)
    B=1<<h
    L=0
    while R**(L+1)*B*(L+2)*2**202 > B**(L+1)*factorial(L+1)*(B*(L+2)-R):L+=1
    L=min(L,92)
    if mMax is None:mMax=(65 if h==22 else 54)
    mMax=min(mMax,L)
    k=64*(R-L)//B
    P=[ceil(D*R**s*8192**k,B**s*factorial(s)*8321**k) for s in range(L+1)]
    T=ceil(D*R**(L+1)*B*(L+2),B**(L+1)*factorial(L+1)*(B*(L+2)-R))
    U=[single(s,r,t,n,O,A) for s in range(L+1)]
    V=[pair(s,r,t,n,O,rows) for s in range(mMax+1)]
    first=sum(a*b for a,b in zip(P,U))+T*D
    F0=ceil(first,2**472)
    out=[]
    S,H=0,first
    for m in range(mMax+1):
        S+=P[m]*V[m]; H-=P[m]*U[m]
        def bud(k):
            N=1<<k
            return ceil(sqrtup(ceil(N*(S*D**2+B*first**2),B))+N*H,2**472)
        out.append([m]+[bud(b) for b in [10,20,30,40]])
    m,k1,k2,k3,k4=min(out,key=lambda z:z[-1])
    maximum=1<<200
    # 1/256 of SU budget, 3/4 for all intermediate tiers, 255/256 for the full population
    rates=[(F0,2**33),(k1,3*2**43),(k2,3*2**47),(k3,3*2**51),(k4,255*2**48)]
    G=max(ceil(a,b) for a,b in rates)
    if dump:return (L,m,U,V[:m+1],F0,k1,k2,k3,k4,G)
    return [L,m,round(200-log2(F0),3),round(200-log2(k4),3),G]+[ceil(a,b) for a,b in rates]
if __name__=='__main__':
    profs=json.load(open(root/'result/parameters.json'))['profiles']
    for x in profs:
        c=x['certificate']
        if (len(sys.argv)==1 and x['id']!=54) or str(x['id']) in sys.argv:
            g=c['grind']
            print(x['id'],g,round(c['msg_trials'],1),propose(c['params']),flush=True)

