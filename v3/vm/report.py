"""Summarise independent warm batches. Each row's duration is a mean over three passes."""
from pathlib import Path
import json,statistics,hashlib
root=Path(__file__).resolve().parents[1]
D=root/'result'
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def rows(ndirs,j,n):
    out=[]
    for d in ndirs:
        a=D/d/f'n{n}_p{j}'
        r=json.loads(a.with_suffix('.json').read_text())
        assert (r['profile'],r['n'],r['repeat'],r['threads'],r['source'])==(j,n,3,10,'frame')
        assert r['proof']==a.with_suffix('.proof').stat().st_size
        assert 'binding=ok' in a.with_suffix('.log').read_text()
        assert r['proof_sha256']==sha(a.with_suffix('.proof'))
        assert r['claims_sha256']==sha(a.with_suffix('.claims'))
        out.append(r)
    return out
def summary(j,n,ndirs):
    rr=rows(ndirs,j,n)
    def cat(k):return [r[k] for r in rr]
    def unique(k):
        a=cat(k)
        assert all(v==a[0] for v in a),[j,k,a]
        return a[0]
    def med(k):return statistics.median(cat(k))
    x={key:unique(key) for key in ('n','profile','threads','code','repeat','guest_hash','claims_sha256')}
    x['runs']=len(rr)
    # Hints may affect the length of dynamic paths. Preserve all records.
    for key in ('prove_s','verify_s','cycles','keccak','memory','committed','peak','proof'):
        x[key]=med(key)
        x[key+'_all']=cat(key)
    x['peak_max']=max(cat('peak'))
    x['signatures_per_s']=n/x['prove_s']
    return x
def main():
    records=[]
    for n in (16,1,4,8):
        runs=('vm-a','vm-b','vm-c') if n==16 else ('vm-batch',)
        for j in ((0,1,61,62,63,64,65,67,68,71,72,77) if n==16 else (0,67,68,62,64)):
            x=summary(j,n,runs)
            print(n,j,x['cycles'],x['keccak'],x['proof'],round(x['prove_s']*1000,2),
                  round(x['signatures_per_s'],2),round(x['verify_s']*1000,3),round(x['peak_max']/2**30,3))
            records.append(x)
    (D/'vm.json').write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Requires Python assertions')
    main()
