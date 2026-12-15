"""Counter-free path schedules and injective constant-sum word numbering.
All choices specified here are illustrative fixed-cost profiles. The ROM
extension to multiple WOTS layers is conditional, as in proofcheck.py.
"""
from parallel import *
from math import ceil
@lru_cache(None)
def fixed(h,u,r,L,c,e):
    f,v=arrays(L,u,r,c,e,2,74,40,True)
    K,m=min((coverage(h,Ra,(f,v[:j+1]),672)[-1],j) for j in range(1,len(v)))
    t=1<<L;O=1<<u;n=counts(c)[e]
    D=(1<<h)*(O*(t*n)**r)**2
    g=len(c)-L
    owners=O+(r-1)*t
    seeds=g*t*owners
    work=up(21*seeds,136)+O-1+owners*(2*t-1+sum(x<<(1+i) for i,x in enumerate(c[:L]))+t*sum(c[L:]))
    V=u+r*(1+L+sum(c[:L])+e)
    small=dict(L=L,u=u,r=r,e=e,c=c,N=n,seeds=seeds,work=work,verify=V,labels=r*len(c)+u)
    assert D<1<<384 and (1<<h)*2<1<<28
    return dict(small,h=h,R=Ra,D=D,limit=0,trials=F(1),work=2*small['work']+1,verify=2*small['verify']+1,
        cover=coverage(h,Ra,(f,v[:m+1]),672),labels=2*small['labels'],grind=1,
        tag='direct',m=m,detached=True,salt_bits=208,k=2,counterless=True)
def direct_code(z,b,long,T):
    w=code(z,b,long,T)
    assert 1<<160<=w['N']<=w['D']<1<<191
    return dict(w,eta=F(up(J,w['N']),J),trials=F(1),limit=0,table=(z+1)*(T+1)*24)
def compute(shape,heights,word):
    u,r,c,e=shape
    g=fixed(sum(heights),u,r,4,c,e)
    w=direct_code(*word)
    sections=tuple((h,w) for h in heights)
    s=cost(g,sections)
    # Salt, marker and packed nodes. No counter on either side.
    s['bytes']-=1
    for field in ('V','kg','static','prep','warm','miss','cold'):s[field]+=1
    s['shard']-=4;s['cache']-=4<<heights[2]
    ch=charge(g,sections,tuple((d,159) for d,_ in MU))
    return g,sections,s

A=(0,1,1,1,2)
B=(0,0,1,1,3,3)
C=(1,1,1,1,1)
# (initial bits, depth, caps, e), heights, (width, base, long, sum)
experiments={
  228:((3,16,A,2),(6,9,9),(47,13,20,205)),
  229:((3,16,A,2),(6,9,9),(51,10,41,180)),
  230:((3,15,A,2),(6,10,9),(50,11,9,188)),
  231:((3,15,A,2),(5,10,10),(50,12,16,178)),
  232:((4,14,A,2),(6,10,10),(50,11,1,190)),
  233:((4,14,A,2),(5,10,11),(52,11,41,164)),
  234:((4,13,B,3),(6,9,9),(48,13,32,190)),
  235:((5,14,C,2),(6,10,10),(52,10,31,172))}
if __name__=='__main__':
    for i,args in experiments.items():
        g,parts,s=compute(*args)
        ch=charge(g,parts,tuple((d,159) for d,_ in MU))
        print(i,'route',round(math.log2(g['D']),3),'rate',round(bits(ch['checks'][-1]['rate']),5),'K',round(bits(g['cover'][-1]),5),
              'word entropy',round(bits(parts[0][1]['eta']),5),*[int(s[z]) for z in ['bytes','V','kg','cold','warm','cache','prep']],flush=True)
