"""Summarize keygen and per-message timing from a single run."""
from pathlib import Path
from statistics import mean,median
import math,sys
def stats(path):
 data=path.read_text().splitlines()
 if len(data)<2:return None
 key=data[0].split();samples=[list(map(float,a.split()[1:])) for a in data[1:]]
 assert key[0]=='keygen' and int(key[1])==10
 assert all(r[0]==1 and r[1]==i for i,r in enumerate(samples))
 P=sorted(r[2]*1000 for r in samples)
 return dict(samples=len(samples),bytes=int(samples[0][8]),kg_s=float(key[2]),keygen=int(key[3]),cache=int(key[5]),sign_avg_ms=mean(P),sign_p50_ms=median(P),sign_p95_ms=P[math.ceil(len(P)*.95)-1],verify_avg_us=mean(r[5]*1e6 for r in samples),sign_mean_perm=mean(r[3] for r in samples),verify_perm=int(samples[0][6]))
if __name__=='__main__':
 for dr in sys.argv[1:] or ['result/test-a']:
    for p in sorted(Path(dr).glob('p*.log')):
        r=stats(p)
        if r:print(p.stem,*(round(v,3) for v in r.values()))
