"""Smaller upper tree and smaller signer cache at the Standard signing quota.
The local functions and the WOTS alphabet are exactly those of their Automated counterpart.
"""
from certificate import *
from proofsearch import rate
from lean_levels import D,ceil as up,sqrtup,factorial
from dataclasses import replace
ROOT=Path(__file__).resolve().parents[1]
R=130687
STD=[(0,159),(10,154),(20,148),(30,144),(40,140)]
def reduce(t,h):
    B=1<<h
    L,m,u,v=t[:4]
    assert (L+2)*B>R
    k=64*(R-L)//B
    P=[up(D*R**s*8192**k,B**s*factorial(s)*8321**k) for s in range(L+1)]
    tail=up(D*R**(L+1)*B*(L+2),B**(L+1)*factorial(L+1)*(B*(L+2)-R))
    F=sum(a*b for a,b in zip(P,u))+tail*D
    S=sum(a*b for a,b in zip(P,v))
    H=F-sum(a*b for a,b in zip(P,u[:m+1]))
    def cover(n):
        N=2**n
        if not n:return up(F,2**472)
        return up(sqrtup(up(N*(S*D**2+B*F**2),B))+N*H,2**472)
    return [cover(nb) for nb,_ in STD]
def prepare(c,t,h,a):
    p=Card(**{k:tuple(v) if type(v)==list else v for k,v in c['params'].items()})
    p=replace(p,h=h,a=a)
    d=c['challenge_domain']>>(c['params']['h']-h)
    w=U//c['wots_domain']
    rates=reduce(t,h)
    gs=[]
    for (nb,b),k in zip(STD,rates):
        m=(2**(408-b)-rate(2**nb,w,0))//2**208
        C=m*U//(k*d)
        if C<1:return
        gs.append(1+(U//((C+1)*d)))
    g=max(max(gs),16)
    g=16*ceildiv(g,16)
    if g>2**20 or g*d>U:return
    costs=p.speeds()
    sg=costs['static']+c['wots_trials']+U/(U//(g*d)*d)
    return p,rates,g,sg
def wallet(idx,h,a,save=False):
    q=next(t for t in json.load(open(ROOT/'result/parameters.json'))['profiles'] if t['id']==idx)
    c=q['certificate']
    tables=json.load(open(ROOT/f'work/proof{idx}.json'))['y']
    v=prepare(c,tables,h,a)
    if v is None:return
    p,rates,g,sg=v
    s=p.speeds()
    print(idx,h,a,s['bytes'],s['verify'],s['keygen'],s['cache'],g,round(sg),flush=True)
    if not save:return
    y=exact.job(p.geom,R,J=13,cut={14:67,15:54,16:44}[h])
    z=p.audit(y,g,R,STD)
    row('wallet',z)
    return dict(id=idx+10,name='Wallet' if idx==62 else 'Wallet-'+q['name'],parent=idx,certificate=z,moments=y,integer_rates=rates)
if __name__=='__main__':
    if len(sys.argv)==1:
        for i in [61,62,63,64,65,67]:
            for h in range(14,17):
                wallet(i,h,h)
    else:
        profiles=[wallet(*map(int,case.split(',')),True) for case in sys.argv[1:]]
        assert all(profiles)
        a=json.load(open(ROOT/'result/parameters.json'))
        a['profiles']=profiles
        (ROOT/'result/wallet.json').write_text(json.dumps(a,indent=2)+'\n')
