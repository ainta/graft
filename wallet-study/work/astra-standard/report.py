from choices import *
from readings import summarize
import math,json,hashlib
def paths(i):
    return [here/'build'/f'{i}{x}.log' for x in ('','-37','-93')]
def encode(x):
    if isinstance(x,F):return [x.numerator,x.denominator]
    raise TypeError(type(x))
def report():
    out={}
    for i in (196,197,198,202):
        title,g,sections,c=choice(i); ch=charge(g,sections)
        row=summarize(i,paths(i));print(row)
        n=c['signer_labels']; h=c['helper_labels']
        packet=(51 if i>=204 else 49)+up(n*162,8)
        witness=4+up(h*162,8)
        assert n+h==c['labels']
        cash={}
        for N in (1,10,50,100,500,1000,2000,5000,100000):
            A=1<<sections[-1][0];distinct=A*(1-(1-1/A)**N)
            cash[N]=dict(expected_blocks=distinct,expected_cache=c['upper']+distinct*c['shard'],
                     expected_per_signature=float(c['warm']+(distinct*float(c['fill'])+c['kg'])/N),
                     next_miss_probability=(1-1/A)**N)
        out[i]=dict(measured=row,graph=g,sections=sections,cost=c,conditional=ch,caching=cash,
              device_bytes=packet,extra_bytes=witness,sha256={p.name:hashlib.sha256(p.with_suffix('.raw').read_bytes()).hexdigest() for p in paths(i)})
    (here/'summary.json').write_text(json.dumps(out,default=encode,indent=2)+'\n')
if __name__=='__main__':report()
