"""Aggregate reproducible repeated batches. Do not drop slow samples."""
from pathlib import Path
from statistics import median,mean
import hashlib,json,math,sys,collections
from summary import stats
root=Path(__file__).resolve().parents[1]
dst=root/'result'
def stat(a):
    a=sorted(a)
    return dict(n=len(a),p50=median(a),mean=mean(a),p95=a[math.ceil(.95*len(a))-1],max=a[-1],min=a[0])
def group(j,dirs):
    paths=[dst/d/f'p{j}.log' for d in dirs]
    if any(not x.exists() for x in paths):return
    pk=set();raw=set();runs=[];sign=[];verify=[]
    for path in paths:
        x=stats(path)
        if not x:return
        pk.add(path.with_suffix('.pk').read_bytes())
        raw.add(hashlib.sha256(path.with_suffix('.raw').read_bytes()).hexdigest())
        x['run']=str(path.parent.name)
        lines=[a.split() for a in path.read_text().splitlines()[1:]]
        assert len(lines)==x['samples'] and len(lines)>0
        dt=[float(a[3])*1e3 for a in lines]
        dv=[float(a[6])*1e6 for a in lines]
        x['verify_p50_us']=median(dv)
        x['verify_p95_us']=stat(dv)['p95']
        x['verify_calls']=int(lines[0][8])
        assert all(int(a[7])==x['verify_perm'] and int(a[8])==x['verify_calls'] for a in lines)
        sign+=dt;verify+=dv;runs.append(x)
    assert len(pk)==len(raw)==1
    same={k:runs[0][k] for k in ('bytes','keygen','cache','verify_perm','verify_calls','samples','sign_mean_perm')}
    assert all(x[k]==v for x in runs for k,v in same.items())
    return dict(**same,rounds=len(runs),pk=pk.pop().hex(),raw_sha256=raw.pop(),sign_ms=stat(sign),verify_us=stat(verify),generation_s=stat([x['kg_s'] for x in runs]),runs=runs)
if __name__=='__main__':
    dirs=sys.argv[1:] or ['test-a','test-b','test-c']
    ans=[]
    for s in [dict(id=0,name='leanSPHINCS Automated'),dict(id=1,name='leanSPHINCS Standard'),*json.load(open(dst/'parameters.json'))['profiles'], *json.load(open(dst/'wallet.json'))['profiles']]:
        m=group(s['id'],dirs)
        if not m:continue
        if s['id']>1:
            z=s['certificate']['speeds']
            assert all(z[n]==m[k] for n,k in [('bytes','bytes'),('verify','verify_perm'),('cache','cache'),('keygen','keygen'),('verify_hashes','verify_calls')])
        ans.append(dict(id=s['id'],name=s['name'],**m))
        print(s['id'],s['name'],m['bytes'],m['verify_perm'],*(round(m[r][k],3) for r in ('sign_ms','verify_us','generation_s') for k in ('p50','mean','p95')))
    if ans:
        (dst/'timing.json').write_text(json.dumps(ans,indent=2)+'\n')
