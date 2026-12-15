"""Directed integer certificate for adaptive multi-user disclosure.

For fixed s we bound the second moment of the fraction of a graph
that can be opened. Row (j,0) has two targets at one owner with j
visits. Row (j,k), j>=k>=1, has distinct owners. Symmetry sorts pairs.
The omitted rows are bounded by inequalities, never by dropping mass.

No use of floating point except in display. All integers arbitrary precision.
"""
from collections import Counter, defaultdict
from math import comb,isqrt,log2,prod
from fractions import Fraction
from itertools import product
from functools import lru_cache
from coverage import up,nwords,local_table,interval_power,histogram

def sqrtup(z):
    return 1+isqrt(z-1) if z else 0

def grid(c,e,L,pos):
    """Count joint CDFs, then apply the transpose of finite differences.

    At a specific target slot x with v>=1 exact visits, a divergent
    visit contributes zeros on all unavailable coordinates. For fixed
    y != x, a histogram key counts choices <= m for an exact visit, a
    visit to y, or a visit to any other slot. Output weights are for
    the first and second powers of #words <= the random maximum.
    """
    c=tuple(c)
    t=1<<L
    assert L>=1 and L in pos and len(c)==L+len(pos)
    ranges=[range(a+1) for a in c]
    @lru_cache(None)
    def A(m):
        return nwords(m,e)
    w={m:(A(m),A(m)**2) for m in product(*ranges)}
    for i in range(len(c)):
        # Comprehension reads the entire previous w.
        w={m:(a-r,b-s) for m,(a,b) in w.items()
            for r,s in [w.get(m[:i]+(m[i]+1,)+m[i+1:],(0,0))]}
    counts=[defaultdict(lambda:[0,0]) for d in range(L)]
    for m,(p,q) in w.items():
        if not (p or q) or A(m)==0:continue
        split=[]
        for j in range(L):
            if m[j] != c[j]:
                split.append(0)
                continue
            # Earlier sibling edges; guards on shared prefixes including the split.
            z=m[:j]+c[j:L]+tuple(m[i] if depth<=j else c[i] for i,depth in enumerate(pos,L))
            split.append(A(z))
        b=sum(z<<(L-j-1) for j,z in enumerate(split))
        for d,z in enumerate(split):
            h=counts[d][A(m),z,b-z]
            h[0]+=p
            h[1]+=q
    return [[(a,b,z,p,q) for (a,b,z),(p,q) in sorted(x.items()) if p or q] for x in counts]

def local_moments(c,e,L,pos,J):
    """Integer numerators M_i[d][j][v,w]; denominator (t*N)^j N^i."""
    n=nwords(tuple(c),e)
    ms=[]
    for hh in grid(c,e,L,pos):
        one=[Counter() for _ in range(J+1)]
        two=[Counter() for _ in range(J+1)]
        for a,z,b,p,q in hh:
            av=1
            for v in range(1,J+1):
                av*=a
                avzw=av
                for w in range(J-v+1):
                    if not avzw:break
                    t0=avzw
                    for j in range(v+w,J+1):
                        one[j][v,w]+=t0*p
                        two[j][v,w]+=t0*q
                        t0*=b
                    avzw*=z
        for j in range(1,J+1):
            for v in range(1,j+1):
                for w in range(0,j-v+1):
                    f=comb(j,v)*comb(j-v,w)
                    one[j][v,w]*=f
                    two[j][v,w]*=f
                    lo=one[j][v,w];hi=two[j][v,w]
                    assert lo<=hi<=n*lo
                    assert lo<=f*n**(j+1)*((1<<L)-2)**(j-v-w)
        ms.append((one,two))
    return ms

def order(j,k):
    return (j,k) if j>=k else (k,j)

def targets(M):
    for total in range(1,M+1):
        for k in range(total//2+1):
            yield total-k,k

def transfer(c,e,L,pos,A,J):
    """Build all small local rows before adding s-j-k outside visits."""
    n=nwords(tuple(c),e)
    t=1<<L
    ms=local_moments(c,e,L,pos,J)
    first=[[comb(j,v)*a for v,a in enumerate(A[j])] for j in range(J+1)]
    second=[[0]*(j+1) for j in range(J+1)]
    for d,(one,two) in enumerate(ms):
        for j in range(1,J+1):
            for v in range(1,j+1):
                assert sum(one[j][v,w] for w in range(j-v+1))==first[j][v]
                k=sum(two[j][v,w] for w in range(j-v+1))
                if d==0:second[j][v]=k
                assert second[j][v]==k
    rows={}
    for j,k in targets(J):
        row=Counter()
        # Probability of x=y is 1/t. A split at d has multiplicity t/2^(d+1).
        if k==0:
            for v in range(1,j+1):row[v,0]=second[j][v]
            for d,(_,two) in enumerate(ms):
                for (v,w),x in two[j].items():
                    if w:
                        row[order(v,w)]+=sqrtup(x*two[j][w,v])<<(L-1-d)
        else:
            for v in range(1,j+1):
                for w in range(1,k+1):
                    row[v+w,0]+=first[j][v]*first[k][w]
            for d,(one,_) in enumerate(ms):
                for (v,w),x in one[j].items():
                    for (a,b),y in one[k].items():
                        row[order(v+b,w+a)]+=(x*y)<<(L-1-d)
        assert all(0<a+b<=j+k and a>=b>=0 and z>=0 for (a,b),z in row.items())
        rows[j,k]=([(a,b,z) for (a,b),z in sorted(row.items()) if z],t*(t*n)**(j+k)*n*n)
    return rows

def initial(s,O,R):
    """At the top, the two challenges choose independent initial owners."""
    p=sum(comb(s,j)*(O-1)**(s-j)*R[j][0] for j in range(1,s+1))
    if O>1:
        p+=(O-1)*sum(comb(s,j)*comb(s-j,k)*(O-2)**(s-j-k)*R[max(j,k)][min(j,k)]
                      for j in range(1,s+1) for k in range(1,s-j+1))
    return up(p,O**(s+1))

def sequence(s,L,n,A,rows,J,O,r,D):
    """Yield upper bounds for s visits, 1,...,r layers. Scale D.
    Use Cauchy on the same histories to bound large distinct-owner
    states. For a large diagonal, at most min(t,j) slots are active.
    If H_x is the future fraction then
      ((1/t) sum Z_x H_x)^2 <= min(1,j/t) (1/t) sum Z_x H_x^2.
    """
    t=1<<L
    big=[(j,k) for j,k in targets(s) if j+k>J and k]
    large={j:([comb(j,v)*A[j][v] for v in range(j+1)],t*(t*n)**j*n) for j in range(J+1,s+1)}
    # Triangle a>=b, a+b<=s. Subscript b=0 means same owner.
    prev=[[D]*(min(j,s-j)+1) for j in range(s+1)]
    for _ in range(r):
        R=[[0]*len(v) for v in prev]
        Y=prev
        for count in range(s,0,-1):
            # Y is prev averaged over s-count outside selections.
            if count<=J:
                for k in range(count//2+1):
                    j=count-k
                    row,den=rows[j,k]
                    R[j][k]=min(D,up(sum(p*Y[a][b] for a,b,p in row),den))
            else:
                vec,den=large[count]
                R[count][0]=min(D,up(min(t,count)*sum(vec[v]*Y[v][0] for v in range(1,count+1)),den))
            # Add one uniformly random slot to the outside assignments.
            # In-place ascending order would need care on a=b.
            if count==1:break
            W=[[0]*(min(j,count-1-j)+1) for j in range(count)]
            for j in range(1,count):
                a,b=Y[j],Y[j+1]
                W[j][0]=up((t-1)*a[0]+b[0],t)
                for k in range(1,len(W[j])):
                    alt=b[k] if k==j else a[k+1]
                    W[j][k]=up((t-2)*a[k]+b[k]+alt,t)
            Y=W
        for j,k in big:
            R[j][k]=sqrtup(R[j][0]*R[k][0])
        prev=R
        yield initial(s,O,R)

def first_sequence(s,t,n,A,O,r,D):
    """First moment, linear kernel with the same outside-visit averaging."""
    rows=[([comb(j,v)*A[j][v] for v in range(j+1)],(t*n)**j*n) for j in range(s+1)]
    ini=[comb(s,j)*(O-1)**(s-j) for j in range(s+1)]
    prev=[D]*(s+1)
    for _ in range(r):
        R=[0]*(s+1)
        Y=prev
        for j in range(s,0,-1):
            vec,den=rows[j]
            R[j]=up(sum(x*y for x,y in zip(Y,vec)),den)
            Y=[up((t-1)*a+b,t) for a,b in zip(Y,Y[1:])]
        prev=R
        yield up(sum(x*y for x,y in zip(ini,R)),O**s)


def law(h,ell,D,tailbits):
    B=1<<h
    k=1
    while k<=ell and comb(ell,k)*(1<<tailbits)>B**k:
        k+=1
    tail=up(comb(ell,k)*D,B**k) if k<=ell else 0
    p=[0]*k
    for s in range(k):
        a,b=interval_power(B-1,B,ell-s,D)
        p[s]=up(comb(ell,s)*b,B**s)
    assert sum(p)+tail>=D
    return p,tail

def optimal(h,nu,first,second,p,tail,D):
    # Use the first min(s,m) visits per graph to keep counts monotone.
    # Rows beyond m contribute only via a first-moment union bound.
    B=1<<h
    mean=sum(x*y for x,y in zip(first,p))+tail*D
    acc=ss=0
    n_tail=sum(p)+tail
    best=nu*mean
    which=0
    fields=None
    for m in range(1,min(len(second),len(first))):
        acc+=p[m]*first[m]
        ss+=p[m]*second[m]
        n_tail-=p[m]
        if m==1:n_tail-=p[0]
        cap2=ss+n_tail*second[m]
        v=sqrtup(up(nu*cap2*D*D,B))
        # E max f <= E f + sqrt(nu E G_cap^2/B) + nu E[G 1_{s>m}]
        candidate=mean+v+nu*(mean-acc)
        if candidate<best:
            which=m
            best=candidate
            fields=[mean,v,nu*(mean-acc),cap2]
    den=D*D
    return dict(mean=Fraction(mean,den),union=Fraction(mean*nu,den),maximal=Fraction(best,den),
           cutoff=which,details=[] if fields is None else [Fraction(x,den) for x in fields])

def moments(h,L,u,r,c,pos,e,ell=1<<24,nu=1<<40,J=10,m=40,bits=416,tailbits=229,
            histogram_fn=histogram):
    D=1<<bits
    c=tuple(c);pos=tuple(pos)
    O=1<<u
    p,tail=law(h,ell,D,tailbits)
    m=min(m,len(p)-1)
    n=nwords(c,e)
    A=local_table(c,e,L,pos,max(len(p)-1,J),histogram_fn)
    rows=transfer(c,e,L,pos,A,J)
    first=[[0]*r]+[list(first_sequence(s,1<<L,n,A,O,r,D)) for s in range(1,len(p))]
    second=[[0]*r]+[list(sequence(s,L,n,A,rows,J,O,r,D)) for s in range(1,m+1)]
    # First moments of clipped histories are monotone by construction.
    for z in range(r):
        res=optimal(h,nu,[a[z] for a in first],[b[z] for b in second],p,tail,D)
        res.update(J=J,m=m,smax=len(p)-1,D=D,n=n,tail=tail)
        yield res

def neglog(x):
    return log2(x.denominator)-log2(x.numerator) if x else float('inf')

