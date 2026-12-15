"""Recompute within-seed medians and per-message ratios relative to Standard."""
import csv, json, sys
from pathlib import Path
from statistics import median
from collections import defaultdict
here=Path(__file__).resolve().parent
src=here.parent/'astra-standard'
def measure(tag):
    rec=json.loads((src/f'{tag}.json').read_text())
    index=defaultdict(dict)
    for offset in (0,37,93):
        with (src/'build'/f'{tag}-{offset}.csv').open() as f:
            lines=list(csv.reader(f))
        assert lines[-1]==['done',str(offset),'80']
        for kind,off,i,*r in lines[:-1]:
            if kind=='sample':
                sample,ops,sign,verify,n,v=r
                assert int(n)==rec[i]['size'] and int(v)==rec[i]['V']
                idx=(int(off),int(sample))
                assert idx not in index[i,'sign']
                index[i,'sign'][idx]=1e3*float(sign)
                index[i,'verify'][idx]=1e6*float(verify)
            if kind=='cold' and r[1]=='1':
                sample,nt,ops,kg,duration=r
                idx=(int(off),int(sample))
                assert idx not in index[i,'first']
                index[i,'first'][idx]=1e3*float(duration)
    out={}
    for i in rec:
        out[i]={}
        for (k,col,n) in [('first','cold1_ms',36),('sign','sign_ms',240),('verify','verify_us',240)]:
            if i=='0' and k=='first':continue
            m=index[i,k];base=index['1',k]
            assert len(m)==n and m.keys()==base.keys() and abs(median(m.values())-rec[i][col])<.000051
            stats=[]
            for off in (0,37,93):
                ids=[x for x in m if x[0]==off]
                assert len(ids)*3==n
                stats.append([round(median(a[x] for x in ids),5) for a in (m,base)])
            out[i][k]={'seed_medians_candidate_and_standard':stats,'ratios_per_seed':[round(a/b,5) for a,b in stats],
                        'median_paired_ratio':round(median(m[x]/base[x] for x in m),5)}
    return out
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    data={t:measure(t) for t in sys.argv[1:] or ['dual','low','fixed']}
    print(json.dumps(data,indent=2))
