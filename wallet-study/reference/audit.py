"""Grouped inclusion and exclusion for the local disclosure probabilities."""
from coverage import up,nwords
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from math import comb
import sys,math,json
def grouped(c,e,L,pos):
    """Equivalent grouping of the signed counts. Each nonzero choice j at
    coordinate i fixes w_i=j and places i in S. Other coordinates are free
    and are counted once at the end. Visit depth-d guards before edge d.
    """
    @lru_cache(None)
    def ways(v,r):return nwords(tuple(sorted(v,reverse=True)),r)
    counts=Counter()
    order=[]
    for d in range(L+1):
        order.extend(i for i,g in enumerate(pos,L) if g==d)
        if d<L:order.append(d)
    def walk(k,v,free,left,b,sign):
        if k==len(c):
            y=ways(free,left)
            a=ways(v,e)
            if a and y:counts[a,b]+=y*sign
            return
        i=order[k]
        delta=(1<<(L-1-i))*ways(v,e) if i<L else 0
        walk(k+1,v,free+(c[i],),left,b+delta,sign)
        for j in range(1,min(left,c[i])+1):
            walk(k+1,v[:i]+(j-1,)+v[i+1:],free,left-j,b,-sign)
    walk(0,c,(),e,0,1)
    return [(a,b,x) for (a,b),x in sorted(counts.items()) if x]
