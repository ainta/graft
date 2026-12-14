"""Rigorous upper and lower enclosures of the combinatorial coverage probability.

No floating point calculations make any acceptance decisions. Python >=3.10.
History count is binomial. All arithmetic in a local row is exact. The optional
fixed-point intervals in the outer recurrence round outwards. Not a ROM prover.
"""
from math import comb, factorial, log2, prod
from functools import lru_cache
from collections import Counter
from itertools import product
from fractions import Fraction
import os
import sys

def up(a,b):
    return (a+b-1)//b

@lru_cache(None)
def nwords(c,e):
    if e < 0 or e > sum(c): return 0
    if not c: return int(e==0)
    return sum(nwords(c[1:],e-i) for i in range(min(c[0],e)+1))

def words(c,e):
    if not c:
        if e == 0: yield ()
        return
    for d in range(min(c[0],e)+1):
        if e-d <= sum(c[1:]):
            for w in words(c[1:],e-d): yield (d,)+w

def histogram(c,e,L,pos):
    """Inclusion-exclusion counts keyed by pair of avoidance counts.

    For chosen bad digits S, a matching slot has a options. All divergent
    slots together have b options. The target slot is fixed by symmetry.
    For a divergence j, count exactly the restrictions at shared guards,
    followed by earlier sibling digits. If j is bad it cannot be this split.
    """
    assert L in pos and len(pos)==len(c)-L and all(0<=d<=L for d in pos)
    assert all(i>=0 for i in c)
    agg = Counter()
    for w in words(c,e):
        for S in product(*[(0,1) if i else (0,) for i in w]):
            v = tuple(d-1 if s else z for s,d,z in zip(S,w,c))
            a = nwords(v,e)
            b = 0
            for j in range(L):
                if S[j]: continue
                cross = v[:j]+c[j:L]+tuple(v[L+k] if p<=j else c[L+k]
                                            for k,p in enumerate(pos))
                b += (1<<(L-j-1))*nwords(cross,e)
            agg[a,b] += (-1)**sum(S)
    return [(a,b,h) for (a,b),h in sorted(agg.items()) if h and a]

def local_table(c,e,L,pos,Q,histogram_fn=histogram):
    """A[j][v] is the integer count of covered choices of target word,
    v matching words, and j-v divergent (slot,word) pairs, positions fixed.
    The terminal guard requires v>0 even for digit zero.
    """
    h = histogram_fn(c,e,L,pos)
    n = nwords(c,e)
    A = [[0]*(j+1) for j in range(Q+1)]
    for a,b,m in h:
        # Collapse the histogram before exponentiation. No cancellation error.
        p = m
        for v in range(1,Q+1):
            p *= a
            term = p
            for j in range(v,Q+1):
                A[j][v] += term
                term *= b
    for j in range(1,Q+1):
        for v in range(1,j+1):
            assert 0 <= A[j][v] <= n**(j+1)*((1<<L)-1)**(j-v)
    assert A[1][1]==n
    return A

def rows(q,t,n,A):
    """Transition from j matching owners to k matching owners at next layer.
    Denominator is n^(q+1)*t^q for every row. The next owner is the slot.
    """
    R = []
    for j in range(q+1):
        d=q-j
        off=[comb(d,z)*(t-1)**(d-z)*n**d for z in range(d+1)]
        rr=[0]*(q+1)
        for v in range(1,j+1):
            f=comb(j,v)*A[j][v]
            for z,p in enumerate(off): rr[v+z] += f*p
        R.append(rr)
    return R, n**(q+1)*t**q

def interval_power(x,y,k,D):
    """Outward rounding of D*(x/y)^k via exponentiation by squaring."""
    a = b = D
    l,h = x*D//y, up(x*D,y)
    while k:
        if k&1: a,b = a*l//D,up(b*h,D)
        l,h = l*l//D,up(h*h,D)
        k>>=1
    return a,b

def conditional(q,t,n,A,u,r,D):
    """Enclose conditional coverage given q hits at the bottom index."""
    if q==0: return 0,0
    if q==1:
        den=(1<<u)*(n*t)**r
        return D//den,up(D,den)
    mat,den = rows(q,t,n,A)
    lo=hi=[D]*(q+1)
    for _ in range(r):
        lo=[sum(p*x for p,x in zip(row,lo))//den for row in mat]
        hi=[up(sum(p*x for p,x in zip(row,hi)),den) for row in mat]
    count=[comb(q,j)*((1<<u)-1)**(q-j) for j in range(q+1)]
    return (sum(x*y for x,y in zip(lo,count))>>(u*q),
            up(sum(x*y for x,y in zip(hi,count)),1<<(u*q)))

def coverage(h,limit,c,e,L,pos,u,r,bits=300,tailbits=194,histogram_fn=histogram):
    """Return lower and upper probability numerators at scale D, cutoff, tail."""
    N=1<<h
    D=1<<bits
    k=1
    while k<=limit and (comb(limit,k)<<tailbits)>N**k:
        k+=1
    # The binomial tail P[X>=k] is at most E[binom(X,k)].
    tail=up(comb(limit,k)*D,N**k) if k<=limit else 0
    A=local_table(c,e,L,pos,max(k-1,1),histogram_fn)
    lo=hi=0
    for q in range(1,k):
        y,z=conditional(q,1<<L,nwords(c,e),A,u,r,D)
        a,b=interval_power(N-1,N,limit-q,D)
        lo+=comb(limit,q)*y*a//(D*N**q)
        hi+=up(comb(limit,q)*z*b,D*N**q)
    return lo,hi+tail,D,k-1,tail

if __name__=='__main__':
    def trial(h,limit,c,e,L,pos,u,r):
        lo,hi,D,Q,tail=coverage(h,limit,c,e,L,pos,u,r)
        print('Q',Q,'coverage bits',log2(D)-log2(hi),log2(D)-log2(lo),'tail bits',
              log2(D)-log2(max(1,tail)),'N',nwords(c,e),flush=True)
    trial(16,340000,(0,0,1,1,5,4,3),5,4,(3,3,4),3,17)
    trial(18,340000,(0,1,1,1,5,5,5),7,4,(4,4,4),4,13)
