"""Summarize alternating one- and two-lane verification runs."""
from pathlib import Path
import csv,json,math,statistics
from collections import defaultdict
root=Path(__file__).resolve().parents[1]
result=root/'result'
def stats(xs):
    xs=sorted(xs)
    return dict(n=len(xs),p50=statistics.median(xs),mean=statistics.mean(xs),
                p95=xs[math.ceil(len(xs)*.95)-1])
def evaluate():
    public={j['id']:j for j in json.loads((result/'timing.json').read_text())}
    all_rows=defaultdict(dict)
    with (result/'verification.csv').open() as f:
        for v in csv.DictReader(f):
            bench,j,i,mode,pos,reps,n=(int(v[k]) for k in
             ('round','profile','sample','paired','position','repetitions','permutations'))
            assert j in public and n==public[j]['verify_perm'] and reps==10 and pos in (0,1)
            assert mode==(j+bench+i+pos)%2
            key=(bench,i,mode)
            assert key not in all_rows[j]
            all_rows[j][key]=float(v['microseconds'])
    assert set(all_rows)==set(public)
    out=[]
    for j,profile in public.items():
        ds=all_rows[j]
        assert len(ds)==12*80*2
        pairs=[(ds[r,i,0],ds[r,i,1]) for r in range(12) for i in range(80)]
        assert all(a>0 and b>0 for a,b in pairs)
        modes=[stats([x[t] for x in pairs]) for t in (0,1)]
        ratio=stats([a/b for a,b in pairs])
        r=[dict(round=k,scalar_us=statistics.median(ds[k,i,0] for i in range(80)),
                  paired_us=statistics.median(ds[k,i,1] for i in range(80))) for k in range(12)]
        out.append(dict(id=j,scalar_us=modes[0],paired_us=modes[1],
             median_paired_speedup=ratio['p50'],rounds=r))
    return out
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions are required.')
    docs=evaluate()
    (result/'vector.json').write_text(json.dumps(docs,indent=2)+'\n')
    for x in docs:print(x['id'],*(round(x[k+'_us']['p50'],2) for k in ('scalar','paired')),round(x['median_paired_speedup'],3))

