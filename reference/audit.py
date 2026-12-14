from sets import *
from moments import moments, neglog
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

def check_one(p,order=12,cut=None):
    if not cut:cut={20:60,21:46,22:37,23:32,24:26}[p.h]
    prob=list(moments(p.h,p.L,p.u,p.r,p.c,p.pos,p.e,J=order,m=cut))[-1]
    assert p.N==prob['n']==nwords(p.c,p.e)
    target=p.strength
    D=prob['D']**2
    x=prob['maximal']
    nu=USERS
    j=comb(nu,2)
    assert p.positions<=2**42 and p.a<=22
    assert p.NW>=2**(target-11) and p.DW>=2**(target+1)
    assert max(len(p.c),p.z)<=255 and p.N<2**32
    assert p.guards*p.n<2**22 and p.z*p.n<2**22
    reps=1+F(j,2**136)
    errpair=j*(F(1,U)+F(1,2**136)*(F(2**42,2**p.bits)+F(2**22,2**(target-11))))
    failbits=math.floor(J*min(p.tw,p.tau))-385
    assert failbits>10000 and errpair<F(1,2**(target+16))
    assert p.keygen<2**32 and p.verify<2**11 and p.static<2**21
    assert 2*J+p.static+2**26<2**34
    # Each non-message, non-prehash public structural or WOTS encoding
    # query tests one role, with at most the common maximum unit cost.
    other=nu*(F(1,U)+F(1,2**192))+reps*max(F(2,2**p.bits),p.eta)
    gamma=p.tau*x
    # prehash collisions for <=2q+1<=3q fresh inputs, q<2^target
    pre=F(9*2**target,2*K)
    beta=other+gamma+pre
    assert beta*2**target<=F(9,10),(p.name,float(beta*2**target))
    # 2^40 keygens, separate direct and request budgets and one verifier
    B_max=(nu<<32)+(1<<(target+34))+2**target+2**27
    assert B_max<=2**(target+35)
    assert beta+errpair+F(nu,2**10000)+F(1,2**(509-2*(target+35)))<F(1,2**target)
    d=p.summary()
    d.update(dict(
        grid=D,tail=prob['tail'],smax=prob['smax'],order=order,cut=prob['cutoff'],tested=cut,
        mean_num=int(prob['mean']*D),maximum_num=int(x*D),terms=[int(y*D) for y in prob['details']],
        mean_bits=neglog(prob['mean']),union_bits=neglog(prob['union']),max_bits=neglog(x),
        union_filtered_bits=neglog(p.tau*prob['union']),gamma_bits=neglog(gamma),
        eta_bits=neglog(p.eta),beta_num=beta.numerator,beta_den=beta.denominator,
        failure_exp=failbits,pair_bits=neglog(errpair),beta_bits=neglog(beta),
        used=float(beta*2**target),other=float(other*2**target)))
    return d

@lru_cache(None)
def table(h,L,u,r,c,pos,e,requests):
 cut={58:157,59:112,60:82,61:62,62:48,63:40,64:36,22:56,23:44,24:36}[h]
 return list(moments(h,L,u,r,c,pos,e,J=12,m=cut,histogram_fn=grouped,ell=requests))[-1]
def prem(p):
 ext=isinstance(p,Long)
 requests=2**64 if ext else 32610000
 pref=168 if ext else 136
 sites=(1<<83) if ext else 1<<46
 assert p.positions<=sites
 Y=table(p.h,p.L,p.u,p.r,p.c,p.pos,p.e,requests)
 result={}
 for users,goal in [(1,p.strength),(1<<40,min(p.strength,130))]:
    np=users*(users-1)
    x=Y['mean'] if users==1 else Y['maximal']
    W=p.keys if ext else 1<<p.a
    rep=1+F(np,1<<pref)
    err=F(np,U)+F(np,1<<pref)*(F(sites,2**p.bits)+F(W,min(t.NW for t in p.tiers) if ext else p.NW))
    rate=F(users,U)+F(users,2**192)+rep*(F(2,2**p.bits)+(max(t.eta for t in p.tiers) if ext else p.eta))+p.tau*x
    if ext:
        base,per=(175,26) if users==1 else (151,111)
    else:
        base,per=(98,26) if users==1 else (113,74)
    # If B ≤ 2^base + q·2^per and 1 ≤ q ≤ 2^goal,
    # (B^2 / 2^509) / q ≤ 2·(2^(2·base) + 2^(2·per+goal))/2^509.
    rpm=F(2**(2*base)+2**(2*per+goal),2**508)
    total=err+rate+rpm
    assert total<1/F(2**goal),(p.name,users,neglog(total))
    result[str(users)]={'goal':goal,'numerator':total.numerator,'denominator':total.denominator,
     'negative_log2':neglog(total),'occupancy_term':neglog(x*p.tau),'cover_num':x.numerator,'cover_den':x.denominator}
 assert (1<<32)*min(p.tau,min(t.tw for t in p.tiers) if ext else p.tw)>1000
 return dict(profile=p.id,quota=requests,order=12,cut=Y['cutoff'],n=p.N,keys=W,sites=sites,prefix=pref,results=result)
if __name__=='__main__':
 root=Path(__file__).resolve().parent
 budget={x['profile']:x for x in json.load((root/'budgets.json').open())}
 old={x['id']:x for x in json.load((root/'certificate.json').open())}
 selected=[int(j) for j in sys.argv[1:]] or [17,20,15,11,9,12,41,36,37]
 if not __debug__:raise RuntimeError("Run the checker without -O")
 for j in selected:
    p=next(p for p in profiles if p.id==j)
    if isinstance(p,Eth):
        b=prem(p);k=budget[j]
        assert (b['n'],b['cut'],b['quota'],b['order'])==(k['n'],k['cut'],k['quota'],k['order'])
        for key,t in b['results'].items():
            assert (t['numerator'],t['denominator'])==(k['results'][key]['numerator'],k['results'][key]['denominator'])
    else:
        k=old[j];b=check_one(p,k['order'],k['tested'])
        for name in ('beta_num','beta_den','maximum_num','mean_num','grid','size'):
            assert b[name]==k[name]
    print(j,'numerical inequalities checked',flush=True)
