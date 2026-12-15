"""Replay the wallet tables and representative examples on a temporary copy."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json,os,subprocess,sys

if not __debug__:
    raise SystemExit("Run Python without -O, so numerical checks are enabled.")
env=dict(os.environ, PYTHON=sys.executable, PYTHONDONTWRITEBYTECODE='1')
env.pop('PYTHONPATH',None)
env.pop('PYTHONHOME',None)
def run(folder,*cmd):
    r=subprocess.run(cmd,cwd=folder,env=env,text=True,capture_output=True)
    if r.returncode:
        print(r.stdout,r.stderr,file=sys.stderr)
        raise SystemExit(r.returncode)
    return r.stdout
def replay(folder,script,file,*args):
    before=json.loads((folder/file).read_text())
    run(folder,sys.executable,'-B',script,*args)
    after=json.loads((folder/file).read_text())
    assert before==after,(script,file)
    return before
src=Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    root=Path(tmp)
    lines=(src/'SHA256SUMS').read_text().splitlines()
    for line in lines:
        expected,name=line.split('  ',1)
        path=Path(name)
        assert not path.is_absolute() and '..' not in path.parts
        data=(src/path).read_bytes()
        assert sha256(data).hexdigest()==expected,name
        output=root/path
        output.parent.mkdir(exist_ok=True,parents=True)
        output.write_bytes(data)
    print('SHA-256 checked:',len(lines),'files',flush=True)
    a=root/'work/astra-standard'
    w=root/'work/standard'
    replay(a,'audit_local.py','evidence.json')
    usage=replay(a,'usage.py','usage.json')
    results=replay(w/'interleave','report.py','summary.json')
    for tag in ['dual','low','fixed']:replay(a,'compare.py',tag+'.json','--'+tag)
    matched=json.loads(run(w,sys.executable,'-B','matched.py'))
    assert matched==json.loads((w/'matched.json').read_text())
    replay(w/'low','assess.py','runs/summary.json','--quick')
    replay(w/'dual','assess.py','runs/summary.json','--quick')
    for script in ['compact.py','history.py']:
        run(a,sys.executable,'-B',script,'225')
    print('Original Wallet and GRAFT 225, seed to first signature (ms):',
        usage['72']['cold1_ms'],usage['225']['cold1_ms'])
    print('Profile | retained bytes | signature bytes | sign (ms) | verify (us)')
    for row in results:
        if row['width']==32 or row['id']==1:
            print(*(row[k] for k in ('id','cache_bytes','signature_bytes','sign_ms','verify_us')),sep=' | ')
    print('Conditional arithmetic for profile 225:',flush=True)
    print(run(a,sys.executable,'-B','proofcheck.py','225').strip())
    if '--native' in sys.argv:
        run(a,'sh','smoke.sh')
        run(w/'interleave','sh','build.sh')
        run(w/'interleave','./sample','1')
        print('Native sign/verify and public assembly checked.')
    print('Stored measurements reproduced from logs. The arithmetic assumes the proposed reduction.')
