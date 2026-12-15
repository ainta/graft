"""Targeted layer exploration, including unbalanced interior caps."""
from itertools import combinations_with_replacement as sets,product,accumulate
from math import prod,log2
from collections import Counter
from pathlib import Path
from functools import lru_cache
import json,sys
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'reference'))
from params import population
@lru_cache(None)
def pop(c,e):return population(c,e)
def words(L,g):
    n=1 if L==6 and g>1 else 2 if L>4 else 3
    for ordered in sets(range(n+2),L):
        if max(ordered)-min(ordered)>2:continue
        if sum(ordered)>[0,0,0,0,10,10,7][L]-(g-1):continue
        if max(ordered)>n and ordered.count(n+1)>1:continue
        for c in sorted({ordered,ordered[::-1],ordered[::2]+ordered[1::2][::-1]}):
            yield c
        if g==1 and max(ordered)<=2:
            for j in range(1,L):
                x=ordered[j:]+ordered[:j]
                if x!=ordered and x!=ordered[::-1] and x!=ordered[::2]+ordered[1::2][::-1]:yield x
def candidates():
    seen=set()
    for L in (5,6,4):
        for g in (1,2,3,4):
            if (L==6 and g>2) or (L==5 and g==4):continue
            t=2**L
            for edge in sorted(set(words(L,g))):
                for e in range(2,8 if g==1 else 6):
                    if L>=5 and e+sum(edge)>(12 if L==5 else 10):continue
                    if L==4 and sum(edge)+e>14:continue
                    if g==4 and e>4:continue
                    for q in sets(range(1,e+1),g):
                        if g>1 and q[-1]-q[0]>2:continue
                        if sum(edge)+sum(q)<2*e-1:continue
                        n=pop(tuple(sorted(edge+q)),e)
                        if n<8 or n>1300:continue
                        m=len(edge)+g
                        r0=int(173./(log2(n)+L))
                        if r0*m>154:continue
                        # More factors are only competitive at larger slot counts.
                        if g>=3 and L==5 and (r0*m>115 or (e+sum(edge)+1+L)*r0>255):continue
                        places=[(L,)*g]
                        if 2<=g<=3:
                            places.extend([(L-1,)*(g-1)+(L,), (L-2,)+(L,)*(g-1)])
                        if g==4:
                            places=[(L-1,L,L,L),(L-1,L-1,L,L)]
                        for pos in places:
                            for gg in (sorted({q,q[::-1]}) if len(set(pos))>1 else [q]):
                                c=edge+gg
                                k=(L,c,e,pos)
                                if k in seen:continue
                                seen.add(k)
                                sk=sum(1<<j for j in pos)
                                G=2*t-1+sum((2<<i)*v for i,v in enumerate(edge))+sum(v<<i for v,i in zip(gg,pos))
                                yield [L,G,sk,1+L+sum(edge)+e,m,n,e,c,pos]
if __name__=='__main__':
    # Retain only geometries new to the baseline catalog.
    prefix=sys.argv[1] if len(sys.argv)>1 else 'e'
    known=set((L,tuple(c),e,tuple(pos)) for L,_,_,_,_,_,e,c,pos in json.load(open(base/'work/ball.json')))
    models=[x for x in candidates() if (x[0],x[-2],x[-3],x[-1]) not in known]
    print(len(models),Counter((x[0],x[4]-x[0]) for x in models),flush=True)
    json.dump(models,open(base/f'work/{prefix}all.json','w'))
    with open(base/f'work/{prefix}scan','w') as out:
        for x in models:print(*x[:7],*x[-2],*x[-1],file=out)
