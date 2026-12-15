"""Untrusted fast enumeration of two identical, independent branches.
Green candidates are recomputed using the two integer paths in proofcheck.py.
Only the small set of declared families is considered, not an optimality proof.
"""
from universal import *
from subprocess import Popen,PIPE,run
from collections import defaultdict
from os import environ
def compile_fast():
    code=(root/'src/leanrank.cpp').read_text()
    code=code.replace('#include "pair.cpp"','#include "../../../src/pair.cpp"')
    # Subgraph histories are independent conditional on a common graph count.
    code=code.replace('bias[o.h][i]*o.F[i]','bias[o.h][i]*o.F[i]*o.F[i]').replace('bias[o.h][i]*o.S[i]','bias[o.h][i]*o.S[i]*o.S[i]')
    assert 'o.F[i]*o.F[i]' in code and 'o.S[i]*o.S[i]' in code
    path=here/'build/search-dual.cpp';path.write_text(code)
    run([environ.get('CXX','c++'),'-std=c++17','-O3','-Wno-return-type',str(path),'-o',str(path.with_suffix(''))],check=True)
def list_cases(expanded=False):
    heights=(24,25,26) if expanded else (24,25)
    min_layers,max_labels,max_verify,max_fixed,min_digest,max_digest=(
        (8,185,430,88000,195,384) if expanded else (7,169,389,67000,185,254))
    for L in (4,3,5):
        t=1<<L
        for edge in itertools.product(range(4 if L<5 else 3),repeat=L):
            if sum(edge)>6:continue
            for g in (1,2,3):
                for guards in itertools.combinations_with_replacement(range(1,5),g):
                    c=edge+guards
                    if sum(c)>11 or math.prod(x+1 for x in c)>192:continue
                    for e in range(1,min(sum(c)//2,5)+1):
                        N=counts(c)[e]
                        if N<3:continue
                        unit=2*t-1+sum(x*(2<<i) for i,x in enumerate(edge))+t*sum(guards)
                        rows=[]
                        for u in (2,3,4,5,6):
                            for r in range(min_layers,22):
                                labels=2*(u+len(c)*r)
                                if labels>max_labels:break
                                verify=1+2*(u+r*(1+L+sum(edge)+e))
                                if verify>max_verify:break
                                owners=(r-1)*t+(1<<u)
                                fixed=2*(unit*owners+(1<<u)-1+up(g*t*owners*21,136))+1
                                if fixed>max_fixed:break
                                for h in heights:
                                    logD=h+2*(u+r*math.log2(t*N))
                                    if logD<min_digest or logD>max_digest:continue
                                    rows.append((h,u,r,labels,verify,fixed,logD))
                        if rows:yield L,c,e,rows
@lru_cache(None)
def wots(z):
    if z<43 or z>57:return []
    return sorted({(q['T'],q['leaf'],q['verify'],float(q['trials']),q['sign'],q['base'],q['long'],float(q['eta']*(1<<159))) for g in
       (100,200,340,500,800,1200,1800,2600,3900,5800,8900,14000) for q in [W(z,g)]})
def raw_scan():
    compile_fast()
    info=[]
    with open(here/'build/search.in','w') as data:
        for L,c,e,rows in list_cases():
            print(L,e,len(c),len(rows),*c,*([L]*(len(c)-L)),file=data)
            for h,u,r,lab,V,G,bits in rows:
                print(len(info),h,u,r,file=data)
                info.append((h,u,r,L,c,e,lab,V,G,bits))
    print('evaluating',len(info),flush=True)
    with open(here/'build/search.in') as source,open(here/'build/search.out','w') as dest:
        run([str(here/'build/search-dual')],stdin=source,stdout=dest,check=True)
    keep=[]
    with open(here/'build/search.out') as lines:
        for line in lines:
            idx,su,mu,_,m=map(float,line.split())
            if mu<145:continue
            h,u,r,L,c,e,l,v,w,d=info[int(idx)]
            g=math.ceil(2**(159-mu)/.30)
            if g>20000 or g>2**(256-d):continue
            g=max(g,2)
            D=(1<<h)*((1<<u)*((1<<L)*counts(c)[e])**r)**2
            rate=J/(D*(J//(g*D)))
            if rate>21000:continue
            keep.append((w+rate,h,u,r,L,c,e,l,v,w,g,mu))
    print('feasible',len(keep),flush=True)
    keep.sort()
    (here/'build/search.json').write_text(json.dumps(keep)+'\n')
    return keep
def rank(keep):
    for h0 in (24,25):
        for maxsize in [6200,6300,6400,6500,6600,6650,6720,6772]:
            for maxv in [795,835,875,910]:
                best=None
                for fixed,h,u,r,L,c,e,l,v,w,g,mu in keep:
                    if h!=h0:continue
                    zmax=min(57,((maxsize-55)*8//162-l-h)//3)
                    if zmax<43:continue
                    for z in range(zmax,max(42,zmax-2),-1):
                        for T,leaf,V,wait,sign,base,long,eta in wots(z):
                            if 2+h+v+3*V>maxv or .25+3*eta+.30+.01>=1:continue
                            warm=1+fixed+2*(sign+wait)+64*(leaf+1)
                            if best is None or warm<best[0]:
                                sz=55+up((l+h+3*z)*162,8)
                                best=(math.ceil(warm),sz,2+h+v+3*V,u,r,L,''.join(map(str,c)),e,w,g,z,base,long,T,round(mu,3))
                if best:print(h0,maxsize,maxv,*best,flush=True)
if __name__=='__main__':
    if '--summary' not in sys.argv:
        print('families',sum(1 for _ in list_cases()),flush=True)
        keep=raw_scan()
    else:keep=json.loads((here/'build/search.json').read_text())
    rank(keep)
