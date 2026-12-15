"""Generate one self-contained local research brief from the checked measurements."""
from pathlib import Path
import json,sys,hashlib,statistics,re,math
from html import escape
here=Path(__file__).resolve().parent
root=here.parent
sys.path[:0]=[str(root/'src'),str(root)]
from upstream import scheme as ls
from fast_targets import trials
D=root/'result'
def rows(f):return json.loads((D/(f+'.json')).read_text())
def dataset():
    t={r['id']:r for r in rows('timing')}
    vector={r['id']:r for r in rows('vector')}
    estimates={r['id']:r for r in rows('evm')}
    families={r['id']:r['certificate'] for a in ['parameters','wallet'] for r in rows(a)['profiles']}
    vm=rows('vm')
    mk=rows('distinct/summary')
    assert sum(r['runs'] for r in vm)==51 and sum(r['runs'] for r in mk)==12
    summary={}
    for j,r in t.items():
        w=r.copy()
        w.pop('pk')
        assert 3==len(w['runs']) and w['samples']==80
        w['evm']=estimates[j]
        w['vector']=vector[j]
        assert all(vector[j][k]['n']==960 for k in ('paired_us','scalar_us'))
        w['vm']={m['n']:m for m in vm if m['profile']==j}
        w['many']=next((m for m in mk if m['profile']==j),None)
        w['requests']=130687 if j==1 or j>70 else 33981680
        if j<2:
            b=ls.AUTOMATED if j==0 else ls.STANDARD
            assert (ls.LIMITS[b],ls.keygen(b),ls.state_bytes(b),ls.SIZE,ls.VERIFY,ls.VERIFY_CALLS)==(
                w['requests'],r['keygen'],r['cache'],r['bytes'],r['verify_perm'],r['verify_calls'])
            assert ls.BITS==159 and ls.MESSAGE==40 and 2*ls.N==40
            w['ideal']=math.ceil(ls.sign(b))
            theorem=(root/'upstream/current/CLAIMS-Costs.lean').read_text()
            calls=dict(re.findall(r'maxSignings := ([0-9_]+)\) \(calls := ([0-9_]+)\)',theorem))
            w['limit']=int(calls[f"{ls.LIMITS[b]:_}"])
        else:
            c=families[j];s=c['speeds'];a,b=trials(c)
            assert (c['requests'],s['keygen'],s['cache'],s['bytes'],s['verify'])==(w['requests'],r['keygen'],r['cache'],r['bytes'],r['verify_perm'])
            assert c['public_key']==40 and c['message_bytes']==40
            w.update(params=c['params'],grind=c['grind'],ideal=c['sign_ceil'],limit=s['static']+a+b,
               fixed=s['static'],trials=[a,b],levels=s['levels'],tiers=[[x['log_users'],x['target']] for x in c['checks']])
            assert w['tiers']==([[0,159],[10,155],[20,151],[30,147],[40,144]] if j<70 else
                [[0,159],[10,154],[20,148],[30,144],[40,140]])
        summary[j]=w
    assert sorted(summary)==[0,1,61,62,63,64,65,67,68,71,72,77]
    legacy=[]
    for f in sorted((D/'legacy').glob('*.log')):
        legacy.append(float(re.search(r'proving time\s+: ([\d.]+) s',f.read_text()).group(1)))
    assert len(legacy)==3 and statistics.median(legacy)==.186
    s=(root/'upstream/current/COMMIT').read_text().strip()
    assert s=='27c690a43fef4df2077002ab50bbbd0fd5c79f49'
    return dict(snapshot='2026-12-14',comparison=s,profile=summary,legacy_s=legacy,
            vm_commit='bbb3612a0fa14ecc0a0f7e829a2ad78e20eb7138',
            draft='b65a019600003b4dd7e8a4b39bc7961f7edecd95')
def main():
    if not __debug__:raise SystemExit("Requires Python assertions")
    obj=dataset()
    summary=json.dumps(obj,separators=(',',':')).replace('<','\\u003c')
    flat=(here/'brief.html').read_text().replace('<!--STYLE-->',(here/'style.css').read_text()).replace(
        '/*SCRIPT*/',(here/'brief.js').read_text()).replace('/*RECORDS*/',summary)
    for k in ('comparison','vm_commit','draft'):
        flat=flat.replace('@@'+k+'@@',escape(obj[k]))
    assert '@@' not in flat
    file=Path(sys.argv[1]) if len(sys.argv)>1 else root/'output/GRAFT-160.html'
    file.parent.mkdir(exist_ok=True,parents=True)
    file.write_text(flat)
    print(file.name,file.stat().st_size,hashlib.sha256(file.read_bytes()).hexdigest())
if __name__=='__main__':main()

