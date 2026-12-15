"""Summarize every record, grouped by profile and public cache width."""
from pathlib import Path
from statistics import median
import math,csv,json
from collections import defaultdict
if not __debug__: raise SystemExit('Run without -O')
here=Path(__file__).resolve().parent
data=defaultdict(dict)
with (here/'timings.csv').open() as f:
    for r in csv.DictReader(f):
        key=(int(r['id']),int(r['slice_width']))
        idx=(int(r['seed']),int(r['message']))
        assert idx not in data[key]
        data[key][idx]=r
expected={(s,j) for s in (0,37,93) for j in range(80)}
assert set(data)=={(1,0)}|{(i,w) for i in (216,220,225) for w in (0,16,32,64)}
out=[]
for (profile,row),samples in sorted(data.items()):
    assert set(samples)==expected
    cache,size={(int(x['cache_bytes']),int(x['bytes'])) for x in samples.values()}.pop()
    assert len({(x['cache_bytes'],x['bytes']) for x in samples.values()})==1
    if row:
        z={216:46,220:48,225:49}[profile]
        assert cache==21462+512*(4+(z*162+7)//8+21*row)
        overhead={int(x['permutations'])-int(data[profile,0][idx]['permutations']) for idx,x in samples.items()}
        assert len(overhead)==1 and min(overhead)>0
    def values(key):return [float(x[key]) for x in samples.values()]
    def p95(t):return sorted(t)[math.ceil(.95*len(t))-1]
    def ratios(vals):
        ratios=[float(samples[idx]['sign_ms'])/float(data[1,0][idx]['sign_ms']) for idx in vals]
        return round(median(ratios),6)
    rec=dict(id=profile,width=row,cache_bytes=cache,signature_bytes=size,n=len(samples),
        sign_ms=round(median(values('sign_ms')),5),p95_ms=round(p95(values('sign_ms')),5),
        verify_us=round(median(values('verify_us')),4),
        sign_p_ratio=ratios(expected),seed_ratios=[ratios(idx for idx in expected if idx[0]==s) for s in (0,37,93)])
    out.append(rec)
    print(profile,row,cache,rec['sign_ms'],rec['p95_ms'],rec['verify_us'],rec['seed_ratios'])
(here/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
