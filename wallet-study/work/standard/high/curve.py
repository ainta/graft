"""Conditional curve of the numerical bound for the unmodified, 26-byte salt profiles.
Use the original bound on salt guessing, including all users. This script does not
prove the three-level reduction. R is varied, all construction parameters are fixed.
"""
from choices import root,here,choice,charge,profiles
from bank import bits,F,up,ceilroot
from recompute import levels
import math,json,sys
sys.path.insert(0,str(root/'reference'))
from moments import law
from functools import lru_cache
D=levels.D
@lru_cache(None)
def weights(h,R):
    return law(h,R,D,248)
def evaluate(key,requests):
    title,g,parts,s=choice(key)
    h,L,u,r,e,c=(g[k] for k in ('h','L','u','r','e','c'))
    assert g['R']==33981680 and max(requests)<1<<32 and 2**72*max(requests)<1<<113
    n=levels.count(c,e);O=1<<u;t=1<<L;B=1<<h;Z=D*D
    local=levels.tables(c,e,L)
    rows=levels.compress(local,L)
    length=max(len(weights(h,R)[0]) for R in requests)
    old=json.loads((here/f"moments-{g['tag']}.json").read_text())
    fs=old['f'][:]; vs=old['v'][:]
    for j in range(len(fs),length):fs.append(levels.single(j,r,t,n,O,local))
    for j in range(len(vs),min(length,101)):vs.append(levels.pair(j,r,t,n,O,rows))
    assert max(fs)<=D and max(vs)<=D
    base=charge(g,parts,((0,159),(10,159),(20,159),(30,159),(40,159)))['checks']
    vals=[]
    for R in requests:
        p,tail=weights(h,R)
        f1=sum(x*y for x,y in zip(fs,p))+tail*D
        low=0;high=f1
        best={b:((1<<b)*f1,0) for b in (10,20,30,40)}
        for j in range(1,min(len(vs),len(p))):
            high-=fs[j]*p[j]; low+=vs[j]*p[j]
            for b in best:
                v=ceilroot(up((1<<b)*(Z*low+B*f1*f1),B))+(1<<b)*high
                best[b]=min(best[b],(v,j))
        best[0]=(f1,0)
        results=[]
        for item in base:
            b=item['d'];v,j=best[b]
            rate=item['rate']-item['terms']['cover']+F(v,Z)/g['trials']
            lam=math.floor(bits(rate))
            assert rate*(1<<lam)<=1<rate*(1<<(lam+1))
            if R<=g['R']:assert lam>=item['b']
            results.append(dict(log_users=b,cut=j,exponent=lam,rate_bits=round(bits(rate),4),
                                numerator=rate.numerator,denominator=rate.denominator))
        vals.append(dict(requests_per_key=R,visits=len(p),tiers=results))
        print(key,R,results[0]['rate_bits'],results[-1]['rate_bits'],results[-1]['cut'],flush=True)
    return vals
if __name__=='__main__':
    if not __debug__:raise SystemExit('Please run without Python -O.')
    requests=(130_687,1<<20,1<<24,33_981_680,67_963_360,135_926_720,339_816_800)
    res={k:evaluate(k,requests) for k in (204,206,208,209)}
    (here/'runs/curve.json').write_text(json.dumps(res,indent=2)+'\n')

