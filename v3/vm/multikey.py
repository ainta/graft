"""One signature per public key. Rebuild and replay 16-key inner proofs locally.
These are public regression seeds. None of the keys controls an account.
"""
import hashlib,os,subprocess,sys,json,statistics
from pathlib import Path
from run import test,root
from replay import check_claims,pilot
sys.path[:0]=[str(root/'evm')]
from frames import fixture,records,PROFILE,sphincs,DATA
ids=(1,77,0,68)
D=root/'result'/'distinct'
def setup(j):
    D.mkdir(exist_ok=True)
    chunks=[]
    for i in range(16):
        f=DATA/f'p{j}-k{i}.raw'
        if i and not f.exists():fixture(j,n=1,ix=i,threads=6)
        next(records(j,i))
        s=80+(PROFILE[j].size if j>1 else sphincs.SIG)
        chunks.append(f.read_bytes()[:s])
    assert len({v[:40] for v in chunks})==16
    assert len({v[40:80] for v in chunks})==16
    (D/f'p{j}.raw').write_bytes(b''.join(chunks))
def run():
    for g,js in zip('abc',(ids,ids[::-1],(68,1,0,77))):
        for j in js:test(j,16,3,'vm-distinct-'+g,'distinct')
def check():
    summary=[]
    for j in ids:
        width=PROFILE[j].size if j>1 else sphincs.SIG
        records0=(D/f'p{j}.raw').read_bytes()
        assert len({records0[(80+width)*k:(80+width)*k+40] for k in range(16)})==16
        for i in range(16):
            _,pk,m,sig=next(records(j,i))
            assert records0[(80+width)*i:(80+width)*(i+1)]==pk+m+sig
        paths=[]
        rows=[]
        for g in 'abc':
            a=root/f'result/vm-distinct-{g}/n16_p{j}'
            r=json.loads(a.with_suffix('.json').read_text())
            assert (r['profile'],r['n'],r['repeat'],r['threads'],r['source'])==(j,16,3,10,'distinct')
            assert r['proof']==a.with_suffix('.proof').stat().st_size
            assert 'binding=ok' in a.with_suffix('.log').read_text()
            assert r['guest_hash']==hashlib.sha256((pilot/'guests'/f'gp5_{0 if j==1 else j}.py').read_bytes()).hexdigest()
            for e in ('proof','claims'):
                assert r[e+'_sha256']==hashlib.sha256(a.with_suffix('.'+e).read_bytes()).hexdigest()
            check_claims(records0,a.with_suffix('.claims').read_bytes(),16,width)
            paths.append(str(a))
            rows.append(r)
        env={k:v for k,v in os.environ.items() if not k.startswith('MATCHED_')}
        env['GRAFT_ID']=str(j)
        sub=subprocess.run([str(pilot/'target/release/check-proof'),*paths],cwd=pilot,
                     check=True,capture_output=True,env=env,text=True)
        assert sub.stdout.count('verified ')==3
        x={'profile':j,'n':16,'keys':16,'repeat':3,'runs':3,'threads':10}
        for k in ('prove_s','verify_s','proof','peak','cycles','keccak'):
            vals=[o[k] for o in rows]
            x[k+'_all']=vals
            x[k]=statistics.median(vals)
        print('replayed',j,'×3, median',x['prove_s'], 'proof byte length', x['proof'])
        summary.append(x)
    (D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Requires Python assertions')
    if 'setup' in sys.argv:
        for i in ids:setup(i)
    if 'run' in sys.argv:run()
    if 'check' in sys.argv:check()

