"""Sensitivity of the same conditional sufficient inequality to signing volume.
These upper bounds on coefficients do not predict an attack. They require the
same unproved ROM extension and the same accounting model as proofcheck.py.
Use a larger tail cutoff so that the bound is informative past the base quota.
"""
from proofcheck import *
from bank import ceilroot
from math import factorial
def covered(h,R,f,v):
    D=1<<672;B=1<<h;U=1<<40;l=len(f)-1
    assert B*(l+2)>R>l
    k=64*(R-l)//B
    num=D*8192**k;den=8321**k
    p=[up(num*R**s,den*B**s*factorial(s)) for s in range(l+1)]
    tail=up(D*R**(l+1)*B*(l+2),B**(l+1)*factorial(l+1)*(B*(l+2)-R))
    y=sum(a*b for a,b in zip(p,f))+tail*D
    sq=0;hi=y;options=[]
    for m in range(1,len(v)):
        hi-=p[m]*f[m];sq+=p[m]*v[m]
        res=ceilroot(up(U*(sq*D**2+B*y**2),B))+U*hi
        options.append((res,m))
    x,m=min(options)
    A=F(y,D**2);K=F(x,D**2)
    # Check against separate unoptimized implementation of the upward bound.
    copy=coverage(h,R,(f,v[:m+1]),672)
    assert A==copy[0] and K==copy[-1]
    return A,K,m
def run(id_,queries):
    c=audit(id_,False)
    g=c['graph'];h=g['h'];D=g['D'];terms=c['terms']
    direct=g.get('counterless',False)
    tau=F(1) if direct else F(g['limit'],1<<256)
    f,v=arrays(g['L'],g['u'],g['r'],tuple(g['c']),g['e'],2,164,78,True)
    base=sum(x for k,x in terms.items() if k not in ('coverage','route_bias'))
    su=F(1,1<<256)+F(1,1<<208)+F(2,1<<162)+sum(w['eta'] for _,w in c['sections'])+F(1,1<<200)
    results=[]
    def rnd(x):return F(ceil(ceil(x*(1<<200))*tau),1<<200)
    for R in queries:
        assert ((1<<40)+R)*(1<<72)+(1<<37)<1<<113
        A,K,m=covered(h,R,f,v)
        bs=su+rnd(A)+(F(R+1,1<<256) if direct else 0)
        bm=base+rnd(K)+(F((1<<40)*R+1,1<<256) if direct else 0)
        if R==Ra:assert bm<=c['total']<F(1,1<<159)
        print(id_,R,'cut',m,'SU',round(bits(bs),4),'MU',round(bits(bm),4),'coverage',round(bits(rnd(K)),5),flush=True)
        results.append(dict(requests=R,cutoff=m,su=bs,mu=bm,su_bits=bits(bs),mu_bits=bits(bm),filtered=rnd(K)))
    return results
def main():
    if not __debug__:raise SystemExit('No -O')
    queries=[130687,1000000,10000000,Ra,40000000,Ra*2,Ra*4,Ra*10]
    results={}
    for i in tuple(map(int,sys.argv[1:])) or (225,222,230):
        results[i]=run(i,queries)
    if len(sys.argv)==1:(here/'overrun.json').write_text(json.dumps(results,indent=2,default=encode)+'\n')
if __name__=='__main__':main()
