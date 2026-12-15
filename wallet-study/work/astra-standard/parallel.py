"""Two independent graph paths with a common index. Conditional on the count
s of signatures selecting that index, independent branch transcript columns
give a product of disclosed route masses. Raise the per-s moments before
binomial averaging. Never square the globally averaged bound."""
from universal import *
from recompute import levels,cross_check
D=levels.D
@lru_cache(None)
def arrays(L,u,r,c,e,k=2,ell=58,m=37,exact_product=False):
    t=1<<L; O=1<<u
    n=levels.count(c,e)
    T=levels.tables(c,e,L)
    cross_check(c,e,L,T)
    rows=levels.compress(T,L)
    def power(y):return y**k if exact_product else up(y**k,D**(k-1))
    f=[power(levels.single(s,r,t,n,O,T)) for s in range(ell+1)]
    v=[power(levels.pair(s,r,t,n,O,rows)) for s in range(m+1)]
    if exact_product:assert f[1]==up(D,O*(t*n)**r)**k
    else:assert f[1]==up(D,(O*(t*n)**r)**k)
    return f,v
@lru_cache(None)
def raw(h,L,u,r,c,e,k=2):
    f,v=arrays(L,u,r,c,e,k)
    return min((coverage(h,Ra,(f,v[:m+1]))[-1],m) for m in range(1,len(v)))
def parallel(h,L,u,r,c,e,G,k=2):
    f,v=arrays(L,u,r,c,e,k)
    A,m=raw(h,L,u,r,c,e,k)
    g=graph(h,u,r,L,c,e,Ra,G,(f,v[:m+1]))
    d=(1<<h)*(g['D']>>h)**k
    M=d*(J//(G*d)); assert 0<M<J
    assert k in (2,4) and 32+21*k<136
    assert (1<<h)*k<1<<28
    return dict(g,D=d,limit=M,trials=F(J,M),work=k*g['work']+1,verify=k*g['verify']+1,
        cover=[v*F(M,J) for v in coverage(h,Ra,(f,v[:m+1]))],labels=k*g['labels'],
        tag='parallel',m=m,detached=True,salt_bits=208,k=k)
def scan():
    families=['s9','v3','v9','s5','s4','s1','s7','v0','t3']
    for name in families:
        _,u,r,L,c,e=specs[name]
        for k in (2,4):
            for x in range(max(2,r//k-1),r//k+(5 if k==2 else 3)):
                for h in (24,25,26):
                    if (1<<h)*k>=1<<28:continue
                    K,m=raw(h,L,u,x,c,e,k)
                    G=1<<(max(1,math.ceil(K*(1<<159)*F(25,8)))-1).bit_length()
                    if G>32768:continue
                    try:g=parallel(h,L,u,x,c,e,G,k)
                    except AssertionError:continue
                    w=code(46,11,23,179)
                    sections=((6,w),((h-6+1)//2,w),((h-6)//2,w))
                    a=cost(g,sections)
                    q=charge(g,sections,tuple((d,159) for d,_ in MU))
                    print(name,'k',k,'r',x,'h',h,'G',G,'m',m,'bits',round(bits(q['checks'][-1]['rate']),4),
                          'total',a['bytes']+15,a['V']+1,math.ceil(a['warm']+1),math.ceil(a['cold']+1),a['cache'],flush=True)
if __name__=='__main__':scan()
