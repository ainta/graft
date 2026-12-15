"""Recheck local numerics and a conservative scalar sufficient inequality.

This is *not* a proof of the new ROM reduction. We check that, if the three
level and disclosure extensions use the stated union bounds, the proposed
constants have room for them. No timings or floating-point comparisons enter
the tests. The optional second pass recomputes the route moments with src/exact.
"""
from choices import *
from recompute import moments
from parallel import arrays
from functools import lru_cache
from pathlib import Path
from math import prod,ceil
import sys,json
sys.path.insert(0,str(root/'src'))
import exact
IDS=(204,205,206,208,209)
DUAL=tuple(range(212,220))
LOW=tuple(range(220,228))
DIRECT=tuple(range(228,236))
@lru_cache(None)
def fresh(name):
    f,v=moments(specs[name],True)
    saved=json.load(open(here/('moments-'+name+'.json')))
    assert saved['f']==f and saved['v']==v
    return f,v
@lru_cache(None)
def replay(h,L,u,r,c,e,R,m):
    geom=[h,L,u,r,list(c),[L]*(len(c)-L),e]
    return exact.job(geom,ell=R,J=10,cut=m)
@lru_cache(None)
def replay_parallel(h,L,u,r,c,e,R,m,k=2):
    # Independent second implementation, following src/exact.py with
    # reference/moments.py. Recompute the two-branch product at scale
    # 2^432 and apply the uncentered low/high bound to the product.
    den=exact.SCALE
    p,tail=exact.dist(h,R)
    Q=len(p)-1;J2=10
    n=counts(c)[e];t=1<<L;pos=(L,)*(len(c)-L)
    A=exact.local_table(c,e,L,pos,min(Q,32),exact.grouped)
    for j in range(len(A),Q+1):A.append([0]+[n**(j+1)*(t-1)**(j-v) for v in range(1,j+1)])
    rows=exact.transfer(c,e,L,pos,A,J2)
    def power(x):return up(x**k,den**(k-1))
    f=[0]+[power(list(exact.first_sequence(s,t,n,A,1<<u,r,den))[-1]) for s in range(1,Q+1)]
    v=[0]+[power(list(exact.sequence(s,L,n,A,rows,J2,1<<u,r,den))[-1]) for s in range(1,m+1)]
    assert f[1]==up(den,((1<<u)*(t*n)**r)**k)
    return F(exact.bounds(f,v,p,tail,h,40,den)[2],den**2)
def encode(v):
    if isinstance(v,F):return [v.numerator,v.denominator]
    raise TypeError(type(v))
def audit(id_,second=True):
    title,g,sections,s=choice(id_)
    assert id_>=204 and g['R']==Ra and g['salt_bits']==208 and g['detached']
    h,L,u,r,c,e=(g[k] for k in ('h','L','u','r','c','e'))
    m=g['m']; k=g.get('k',1)
    direct=g.get('counterless',False)
    if direct:f,v=arrays(L,u,r,tuple(c),e,k,74,40,True)
    else:f,v=fresh(g['tag']) if k==1 else arrays(L,u,r,tuple(c),e,k)
    assert k in (1,2) and (1<<h)*k < 1<<28 and (k==1 or 32+k*21<136)
    assert k*r*e<=112 and len(c)-L<=3
    assert len(v)>m and 0<m<len(f)<Ra
    assert len(sections)==3 and sum(a for a,_ in sections)==h<28
    U=1<<40; A=1<<80
    chars=[(x[1]['base']-1,)*(x[1]['z']-x[1]['long'])+(x[1]['base'],)*x[1]['long'] for x in sections]
    assert 0<g['D']==(1<<h)*((1<<u)*((1<<L)*counts(c)[e])**r)**k<J
    if direct:
        assert g['limit']==0 and g['D']<(1<<384) and k==2
        tau=F(1)
    else:
        assert g['limit']==g['D']*(J//(g['grind']*g['D'])) and g['limit']>0
        tau=F(g['limit'],J)
    assert (1<<20)*tau>=1
    for caps,(_,w) in zip(chars,sections):
        assert w['N']==counts(caps)[w['T']]>=1<<128
        assert 0<w['D']==prod(d+1 for d in caps)<J
        if direct:
            assert w['D']<1<<191 and w['eta']==F(up(J,w['N']),J) and w['eta']<=F(1,1<<128)
        else:
            assert w['eta']==F(J//w['D'],J)
            assert F(1,1<<20)<=w['eta']*w['N']<1
    # Explicit accounting. Single profile, all users, both directions to the
    # underlying permutation. Each signing request is charged in multi-user mode.
    fine=charge(g,sections,tuple((d,159) for d,_ in MU))
    site=fine['sites']+1  # extra marker-binding root
    count=0;z=1<<h
    for a,_ in sections:count+=z;z>>=a
    assert z==1 and count<=1<<27 and site<=1<<46
    assert 0<g['seeds']*21<1<<24 and max(len(w) for w in chars)*21<1<<24
    # Padded inputs for node digests, both counters and the binding root.
    assert 32+21*(len(c)-L+1)<136 and 32+13+40+26+4<136
    assert 32+21+4<136 and 32+13+21<136 and s['V']<1<<12
    # Worst-case real setup, including all top tickets. Each subtree and each
    # opening apart from the trials makes at most 2^47 calls per aggregate
    # operation. Counting up to 2^25 permutations per sponge is a loose cap.
    top=1<<sections[-1][0]
    assert site+top*(1<<32)+4*(1<<32)+100 < 1<<47
    # (2^113 + q*2^73)^2 <= q*2^309 for 1 <= q <= 2^159.
    assert (1<<226)+(1<<187)+(1<<(146+159)) <= 1<<309
    assert (U+Ra)*(1<<72)+(1<<37) < 1<<113
    # 152-bit prefix and a 104-bit marker. Charge both seed and full
    # identifier coincidences, plus same-position collisions and equal
    # WOTS words in all hierarchies, even for unreached addresses.
    terms=dict(setup=A*(F(2,1<<256)+F(1,1<<152)*(F(1<<46,1<<162)+F(1<<27,1<<128))),
            guessing=U*(F(1,1<<256)+F(1,1<<208)),
            structure=(1+F(1,1<<72))*F(2,1<<162),
            wots=(1+F(1,1<<72))*sum(w['eta'] for _,w in sections),
            transfer=F(1,1<<200))
    # Total variation of X mod D for uniform 640-bit X is at most
    # D/2^640, hence <=2^-256. Couple all U*R private histories.
    # For a fresh trial charge a further 2^-256 per public query.
    if direct:terms['route_bias']=F(U*Ra+1,1<<256)
    C=coverage(h,Ra,(f,v[:m+1]),672 if direct else 336)[-1]
    assert tau*C==g['cover'][-1]
    # Round unfiltered and filtered coverage UP to 2^-200 as in the paper.
    ku=ceil(C*(1<<200))
    terms['coverage']=F(ceil(ku*tau),1<<200)
    total=sum(terms.values())
    assert fine['checks'][-1]['rate']<=total< F(1,1<<159)
    assert (1<<408)%total.denominator==0
    # Exhaustion and simultaneous timing bounds over every possible context
    # for this fixed parameter set. 0.69315 is an upward bound for ln 2.
    tw=1/sections[0][1]['trials']
    assert all(w['trials']==1/tw for _,w in sections)
    contextM=152+104+320+208
    contextW=152+32+162
    Bm=1 if direct else ceil(F(69315,100000)*(contextM+161)/tau)
    Bw=1 if direct else ceil(F(69315,100000)*(contextW+161)/tw)
    assert max(Bm,Bw)<1<<32
    assert min(tau,tw)*(1<<32)>4095
    static_cold=s['cold']-1/tau-3/tw
    assert static_cold.denominator==1
    independent=None
    if second:
        if k==1:
            y=replay(h,L,u,r,tuple(c),e,Ra,m)
            independent=tau*F(y['tiers'][40][2],y['den'])
        else:
            independent=tau*replay_parallel(h,L,u,r,tuple(c),e,Ra,m,k)
        assert total-terms['coverage']+independent<F(1,1<<159)
    return dict(id=id_,title=title,graph=g,sections=sections,cost=s,sites=site,wotskeys=count,
          terms=terms,total=total,numer408=int(total*(1<<408)),threshold408=1<<(408-159),
          coverage_numer200=ku,rate_bits=bits(total),rate_fraction=float(total*(1<<159)),
          exact_second_coverage=independent,first_cut=len(f)-1,second_cut=m,
          message_cap=Bm,wots_cap=Bw,warm_absolute=s['static']+Bm+2*Bw,
          cold_absolute=int(static_cold)+Bm+3*Bw)
def main():
    if not __debug__:raise SystemExit('Run without -O')
    check=not '--fast' in sys.argv
    selected=DIRECT if '--fixed' in sys.argv else LOW if '--low' in sys.argv else DUAL if '--dual' in sys.argv else IDS
    ids=[int(x) for x in sys.argv[1:] if x.isnumeric()] or list(selected)
    results=[]
    for i in ids:
        rec=audit(i,check); results.append(rec)
        print(i,'coarse bits',round(rec['rate_bits'],6),'budget',round(rec['rate_fraction'],6),
          'independent coverage',round(bits(rec['exact_second_coverage']),5) if check else 'omitted',
          'absolute cap',rec['warm_absolute'],rec['cold_absolute'],flush=True)
    path='rates.json' if check else 'rates-fast.json'
    if selected==DUAL:path='dual-'+path
    if selected==LOW:path='low-'+path
    if selected==DIRECT:path='fixed-'+path
    if tuple(ids)==selected:(here/path).write_text(json.dumps(results,default=encode,indent=2)+'\n')
if __name__=='__main__':main()
