"""Summarize the on-device experiment without discarding observations."""
from collections import defaultdict
from statistics import median
from pathlib import Path
from math import ceil
import csv,json
here=Path(__file__).resolve().parent
a=defaultdict(lambda:defaultdict(list));seeds=[]
for row in csv.reader((here/'build/usability.csv').open()):
    if row[0]=='done':
        seeds.append(int(row[1]));continue
    b=a[int(row[2])]
    if row[0]=='setup':
        kg,k,fill,f,cache=map(float,row[3:])
        b['KG_ms'].append(1000*kg);b['KG'].append(k);b['bytes_cached'].append(cache)
        b['fill_s'].append(fill);b['fill'].append(f)
        continue
    assert row[0]=='sample'
    mode=row[3];i,t,p,v,V,n=map(float,row[4:])
    if mode=='full' and i>=80:mode='all_rows'
    b[mode+'_ms'].append(t*1000)
    b[mode+'_perms'].append(p)
    if mode=='full':
        b['verify_us'].append(v*1e6);b['V'].append(V);b['bytes'].append(n)
assert seeds==[0,37,93]
res={}
for i,b in sorted(a.items()):
    assert len(b['full_ms'])==240 and len(b['cold1_ms'])==len(b['cold8_ms'])==6
    assert len(b['KG_ms'])==3
    if i==225:
        assert len(b['leaf_ms'])==len(b['top1_ms'])==len(b['top8_ms'])==len(b['all_rows_ms'])==96
        assert all(y==x+1020 for x,y in zip(b['all_rows_perms'],b['leaf_perms']))
        assert b['top1_perms']==b['top8_perms']
    a1={key:round(median(values),5) for key,values in b.items()}
    a1['p95_ms']=round(sorted(b['full_ms'])[ceil(.95*len(b['full_ms']))-1],5)
    res[i]=a1;print(i,a1)
(here/'usage.json').write_text(json.dumps(res,indent=2)+'\n')
