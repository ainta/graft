#!/usr/bin/env python3
"""Recompute each native table and test the paired data without an AWS account."""
from pathlib import Path
import csv,hashlib,statistics as stats
from collections import defaultdict

root=Path(__file__).resolve().parent
data=root/'measurements'
def rows(path):
    with (data/path).open() as f:
        return list(csv.DictReader(f))
def require(ok,where):
    if not ok:raise ValueError(where)
def close(x,y):
    return abs(float(x)-float(y))<=1e-8
def triple(ts):
    return stats.quantiles(ts,n=4,method='inclusive')
timings=defaultdict(dict)
wire={1:6772,72:3799,77:3819}
path_cost={1:920,72:567,77:391}
digests={}
def add(cpu,p,build,key,metric,cost):
    t=timings[cpu,p,build,metric]
    require(key not in t and cost>0,'duplicate or invalid measurement')
    t[key]=cost

for cpu,host in [('c8g','graviton4'),('c7i','xeon')]:
    matched=defaultdict(list)
    for r in rows(host+'/native.csv'):
        p=int(r['id'])
        key=int(r['seed']),int(r['message'])
        require(int(r['bytes'])==wire[p] and int(r['verify_permutations'])==path_cost[p],'native work')
        logical=int(r['sign_permutations'])-int(r['unused_lanes'])
        label=(p,key)
        require(digests.setdefault(label,r['sha256'])==r['sha256'],'cross-build/cross-CPU bytes')
        matched[label].append(logical)
        if key[1]<80:
            add(cpu,p,r['build'],key,'sign_ms',float(r['sign_s'])*1000)
            add(cpu,p,r['build'],key,'verify_us',float(r['verify_s'])*1e6)
    require(len(matched)==3*3*82 and all(len(v)==2 and v[0]==v[1] for v in matched.values()),'logical work')
    for r in rows(host+'/group.csv'):
        p=int(r['id']);trial=int(r['trial']);start=int(r['start'])
        require(int(r['permutations'])==16*path_cost[p] and start==16*(trial%4),'group workload')
        mode='tuned-serial' if r['mode']=='serial' and r['build']=='tuned' else r['build']
        add(cpu,p,mode,(trial,start),'batch_us',float(r['seconds'])*1e6)
    for r in rows(host+'/keygen.csv'):
        p=int(r['id'])
        require(int(r['cache_bytes'])==(41140 if p==1 else 49140),'cache')
        add(cpu,p,r['build'],(int(r['seed']),int(r['repetition'])),'keygen_'+r['threads']+'_ms',float(r['seconds'])*1000)
seen=set()
for r in rows('native-summary.csv'):
    key=r['cpu'],int(r['id']),r['mode'],r['metric'];seen.add(key)
    ts=list(timings[key].values())
    require(len(ts)==int(r['samples']),'sample count')
    require(all(close(x,r[k]) for x,k in zip(triple(ts),('q1','median','q3'))),'quartiles')
require(set(timings)==seen and len(seen)==66,'all summaries')
pairs=rows('native-effects.csv')
for r in pairs:
    c,p,m= r['cpu'],int(r['id']),r['metric']
    t=timings[c,p,'tuned',m]
    profile,build={'before':(p,'original'),'lean':(1,'tuned'),'serial':(p,'tuned-serial')}[r['comparator']]
    b=timings[c,profile,build,m]
    require(t.keys()==b.keys(),'matching observations')
    ratios=[t[k]/b[k] for k in t]
    require(sum(v<1 for v in ratios)==int(r['pairs_lower']),'paired counts')
    ratio=stats.median(t.values())/stats.median(b.values())
    require(close(r['change_percent'],100*(ratio-1)) and close(r['speedup'],1/ratio),'effect size')
    require(all(close(x,r[k]) for x,k in zip(triple(ratios),('paired_ratio_q1','paired_ratio_median','paired_ratio_q3'))),'paired quartiles')
for r in rows('crosscheck.csv'):
    raw=(root/'fixtures'/('same-'+r['id']+'.raw')).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==r['fixtures_sha256'],'batch fixture')
print('Verified',len(seen),'summaries and',len(pairs),'paired comparisons on both CPUs.')
