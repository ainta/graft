"""Expand the proof-compatible terminal-guard search without the grid of non-terminal guards."""
from itertools import product,combinations_with_replacement
from math import log2,prod
import json,sys,collections
from pathlib import Path
from expand import pop
def models():
    # Earlier candidates include off-centre caps and optional singleton edge coordinates.
    for tag in ['b','e']:
        for x in json.load(open(f'work/{tag}all.json')):
            L,_,_,_,m,n,e,c,pos=x
            if L<=6 and min(pos)==L and prod(1+a for a in c)<4096 and sum(c)<32 and n>3 and e<32:
                yield L,tuple(c),e
    # Extend terminal guards for compact/fast verification points; the last guard
    # coordinate can be cheaper than an extra edge at full depth.
    for L in (3,4,5,6):
        bound={3:6,4:4,5:3,6:3}[L]
        for w in combinations_with_replacement(range(bound+1),L):
            if not 1<=sum(w)<=11:continue
            for g in range(1,4):
                for caps in combinations_with_replacement(range(1,7),g):
                    if sum(caps)>13 or sum(caps)+sum(w)>26:continue
                    if prod(1+a for a in w+caps)>=4096:continue
                    # Low product bounds limit the total word population.
                    for e in range(max(caps[-1],2),min(9,(sum(w+caps)+1)//2)+1):
                        n=pop(w+caps,e)
                        if n<7 or n>=2048:continue
                        r=round(188/(L+log2(n)))
                        if r*(L+g)>153:continue
                        if (1+L+sum(w)+e)*r>480:continue
                        if g==1 and sum(w)+e>15 and L>=5:continue
                        if g>1 and L>=5 and ((1+L+sum(w)+e)*r>275 or (L+g)*r>110):continue
                        if r*(L+g)>128 and r*(1+L+sum(w)+e)>390:continue
                        # Cyclic shifts move cost from large groups at the leaves to the root.
                        rotations=(w,w[::-1]) if sum(w)+e>11 else [w[i:]+w[:i] for i in range(L)]
                        for x in rotations:yield L,x+caps,e
def catalog():
    seen=set()
    for L,c,e in models():
        item=(L,c,e)
        if item in seen:continue
        seen.add(item)
        n=pop(tuple(sorted(c)),e)
        g=len(c)-L;t=1<<L
        if g>3 or 8*(L+log2(n))+2*log2(n)+log2(prod(k+1 for k in c))>=159:continue
        z=2*t-1+sum(k*(2<<j) for j,k in enumerate(c[:L]))+t*sum(c[L:])
        yield [L,z,t*g,1+L+sum(c[:L])+e,len(c),n,e,c,(L,)*g]
if __name__=='__main__':
    tag=sys.argv[1] if len(sys.argv)>1 else 'k'
    xs=list(catalog())
    json.dump(xs,open(f'work/{tag}all.json','w'))
    with open(f'work/{tag}scan','w') as f:
        for a in xs:print(*a[:7],*a[7],*a[8],file=f)
    print(len(xs),collections.Counter(r[0] for r in xs))
