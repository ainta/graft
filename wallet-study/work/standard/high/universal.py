"""Three authentication levels, automatic quota regardless of cache.
No sampler approximations in rate/size decisions. Integer coverage vectors are
recomputed by recompute.py. All generated files stay in this directory.
"""
import json,math,itertools,sys
from pathlib import Path
from functools import lru_cache
from bank import J,up,bits,F,graph,code,coverage,counts,root
from recompute import specs,best
here=Path(__file__).resolve().parent
Rs=130687
Ra=33981680
MU=((0,159),(10,155),(20,151),(30,147),(40,144))
STD=((0,159),(10,154),(20,148),(30,144),(40,140))
@lru_cache(None)
def data(name,delta):
    p=specs[name]
    h,u,r,L,c,e=p
    x=json.load((here/('moments-'+name+'.json')).open())
    assert x['name']==name and x['p']==json.loads(json.dumps(p))
    f,v=x['f'],x['v']
    R=Ra if delta else Rs
    tiers=MU if delta else STD
    def score(j):
        rates=coverage(h+delta,R,(f,v[:j+1]))
        value=max([4*(1<<159)*rates[0]]+[k*(1<<b) for (_,b),k in zip(tiers[1:],rates[1:])])
        return value,j
    opt,j=min(score(j) for j in range(1,len(v)))
    return p,(f,v[:j+1]),opt,j
def makeg(name,grind=None,delta=8):
    (h,u,r,L,c,e),levels,opt,j=data(name,delta)
    grind=grind or up(math.ceil(opt*F(6,5)),16)*16
    g=graph(h+delta,u,r,L,c,e,Ra if delta else Rs,grind,levels)
    return dict(**g,tag=name,m=j)
def charge(g,sections,tiers=MU):
    # Conservative sum of eta, although the addresses of the layers are disjoint.
    assert sum(h for h,q in sections)==g['h']
    h,u,r,L,c,e=[g[t] for t in ('h','u','r','L','c','e')]
    t=1<<L; O=1<<u
    B=1<<h
    sites=B*(r*max(O,t)*(len(c)+1)*t*(max(c)+1)+(u+1)*O+1)
    eta=F(0); pairs=F(0)
    for a,q in sections:
        sites+=B*(q['z']*256+2+a)
        pairs+=F(B,q['N'])
        eta+=q['eta']
        B>>=a
    if g.get("detached"):sites+=1  # root binding the public marker
    assert B==1
    # Sites count the padded positions. The concrete lazy algorithm needs
    # far fewer hash calls, even in the counter-exhaustion case.
    assert sites<1<<47
    rows=[]
    for (d,b),k in zip(tiers,g['cover']):
        users=1<<d
        A=users*(users-1)
        prefix=1+F(A,1<<152)
        terms=dict(setup=A*(F(2 if g.get("detached") else 1,J)+F(1,1<<152)*(F(sites,1<<162)+pairs)),
          guess=users*(F(1,J)+F(1,1<<g.get("salt_bits",192))),structural=prefix*F(2,1<<162),
          wots=prefix*eta,cover=k,transfer=F(1,1<<200))
        total=sum(terms.values())
        assert total< F(1,1<<b),(g['tag'],d,b,bits(total))
        rows.append(dict(d=d,b=b,rate=total,usage=total*(1<<b),terms=terms))
    return dict(sites=sites,checks=rows)
@lru_cache(None)
def W(z,tc=1000,log_goal=162):
    b=next(b for b in range(2,256) if (b+1)**z>=1<<log_goal)
    long=next(i for i in range(z+1) if (b+1)**i*b**(z-i)>=1<<log_goal)
    D=(b+1)**long*b**(z-long)
    v=counts((b-1,)*(z-long)+(b,)*long)
    t=next(i for i,x in enumerate(v) if x*(J//D)*tc>=J)
    return code(z,b,long,t)
def cost(g,sections):
    # sections are (height, WOTS) from the bottom to the top.
    # The signer always generates all leaves of the bottom tree and signs its
    # root using the middle WOTS. The public helper supplies everything above.
    assert len(sections)==3 and sum(h for h,q in sections)==g['h']
    (d,l),(b,m),(a,t)=sections
    def tree(n,q):return ((q['leaf']+1)<<n)-1
    kg=tree(a,t)+1
    bottom=tree(d,l)
    mid=tree(b,m)
    labels=g['labels']+g['h']+sum(q['z'] for _,q in sections)
    sig=40+up(labels*162,8)
    verify=1+g['verify']+g['h']+sum(q['verify'] for _,q in sections)
    static=1+g['work']+l['sign']+m['sign']+bottom
    warm=static+g['trials']+l['trials']+m['trials']
    fill=mid+t['sign']+t['trials']
    cold=kg+warm+fill
    # Cache at the helper: all nonroot nodes of each middle subtree,
    # packed WOTS top signatures, and all nonroot nodes of the top tree.
    topcache=((2<<a)-2)*21
    shardcache=((2<<b)-2)*21+up(162*t['z'],8)+4
    return dict(bytes=sig,V=verify,labels=labels,kg=kg,bottom=bottom,mid=mid,
        warm=warm,miss=warm+fill,cold=cold,fill=fill,static=static,
        upper=topcache,shard=shardcache,cache=topcache+(shardcache<<a),prep=kg+(1<<a)*fill,
        signer_labels=g['labels']+d+l['z']+m['z'],helper_labels=b+t['z']+a)
def show(g,sects,title=''):
    s=cost(g,sects); ch=charge(g,sects)
    print(title,g['tag'],g['h'],g['grind'],[round(bits(x['rate']),4) for x in ch['checks']])
    print('sections',[(a,q['z'],q['base'],q['long'],q['T'],round(float(q['trials']),1)) for a,q in sects])
    print({k:math.ceil(v) for k,v in s.items()},flush=True)
    return s
def test():
    for name in ('s0','b0','s3','s4','s5','s6','s7','s8','s9','s10','a1','a2','a3','a5','t3'):
        g=makeg(name)
        for z,tc in [(35,1000),(40,1800),(44,3000)]:
            q=W(z,tc)
            d=6; a=9; b=g['h']-d-a
            sects=((d,q),(b,q),(a,q))
            ch=charge(g,sects); s=cost(g,sects)
            print(name,z,g['h'],g['grind'],s['bytes'],s['V'],*(math.ceil(s[t]) for t in ['kg','cold','warm','cache','prep']))
if __name__=='__main__':test()
