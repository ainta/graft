"""Public-helper provisioning under distinct uniformly distributed messages.
Work counts omit network, storage and the final verifier. Warm/cold are
analytical means for profiles with rejection sampling. Count the cost of
deriving the prefix once if creating a public key from a seed.
"""
from fractions import Fraction as F
from math import ceil,expm1,log1p
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
def ceil8(n):return (n+7)//8
def value(x):return F(*x) if isinstance(x,list) else x
def record(i):
    name='fixed-' if i>=228 else 'low-' if i>=220 else 'dual-' if i>=212 else ''
    return next(r for r in json.loads((here/f'{name}rates.json').read_text()) if r['id']==i)
def metrics(i):
    d=record(i);s={k:value(v) for k,v in d['cost'].items()};z=d['sections'][0][1]['z']
    low,middle,upper=(x[0] for x in d['sections'])
    a=1<<upper;b=1<<middle
    full=s['cache'];part=s['shard'];top=s['upper']
    fixed=i>=228
    proof=ceil8(z*162)+(0 if fixed else 4)
    assert part==21*(2*b-2)+proof and top==21*(2*a-2)
    assert full==top+a*part
    lean=ceil8(a*162)+a*(ceil8(b*162)+proof)
    assert s['prep']==s['kg']+a*s['fill'] and s['cold']==s['kg']+s['warm']+s['fill']-1
    # With the top cached and no branch data on a miss, deriving the
    # identifier and opening the lower part costs the ordinary warm price.
    assert s['miss']==s['warm']+s['fill']
    # Rebuilding authentication paths from just the leaf rows skipping the
    # root of each public tree costs a-2 + b-2 hashes with breadth-first traversal.
    plus=a+b-4
    assert 0<=plus<=4096
    # A stream of distinct requests with uniform independent routes touches
    # E[distinct shards] = a(1-(1-1/a)^n). This is a workload model.
    budgets=[1,2,10,50,100,250,500,512,1000,2000,10000,130687,33981680]
    plans=[]
    for n in budgets:
        touch=-a*expm1(n*log1p(-1./a))
        hit=(n-touch)/n
        c=s['cold']*n
        t=s['kg']+s['miss']*n
        f=s['prep']+s['warm']*n
        lazy=float(s['kg']+s['warm']*n)+touch*float(s['fill'])
        plans.append(dict(n=n,touch=round(touch,3),hit_fraction=round(hit,6),
           expected_bytes=round(top+part*touch),seed_per_sign=ceil(c/n),
           top_per_sign=ceil(t/n),full_per_sign=ceil(f/n),lazy_per_sign=ceil(lazy/n)))
    # Full cache versus restoring every time: N*cold >= prep + N*warm.
    crossover=ceil(s['prep']/(s['cold']-s['warm']))
    vs_top=ceil((s['prep']-s['kg'])/(s['miss']-s['warm']))
    assert vs_top==a
    # Size of the end-device packet vs minimum transmitted public proof.
    out=ceil8(s['signer_labels']*162)+39+(0 if fixed else 12)
    proofsize=ceil8(s['helper_labels']*162)+(0 if fixed else 4)
    assert s['bytes']<=out+proofsize<=s['bytes']+1
    return dict(id=i,branches=a,middle_leaves=b,top_bytes=top,branch_bytes=part,all_bytes=full,
        leaf_bytes=lean,leaf_extra=plus,device_packet=out,helper_proof=proofsize,
        crossover_seed=crossover,crossover_top=vs_top,mean_touched=plans)
def main():
    ids=[204,212,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235]
    rows=[metrics(i) for i in ids]
    (here/'cacheplans.json').write_text(json.dumps(rows,indent=2)+'\n')
    for i in list(map(int,sys.argv[1:])) or [225]:
        row=metrics(i)
        print({k:v for k,v in row.items() if not isinstance(v,list)})
        print('n distinct_shards reused_fraction expected_bytes seed top full lazy')
        for v in row['mean_touched']:print(*v.values())
if __name__=='__main__':main()
