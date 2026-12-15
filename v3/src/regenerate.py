"""Rebuild the GP5 integer data in a separate directory and demand equality on every integer."""
from pathlib import Path
import sys,shutil,subprocess,tempfile,json
root=Path(__file__).resolve().parents[1]
def exact(x):
    if type(x) is float:return None  # presentation only
    if isinstance(x,(list,tuple)):return list(map(exact,x))
    if isinstance(x,dict):return {k:exact(v) for k,v in x.items()}
    return x
def run(p,cmd):
    print('Running',cmd,flush=True)
    subprocess.run([sys.executable,*cmd.split()],cwd=p,check=True)
def regen():
    with tempfile.TemporaryDirectory() as temp:
        p=Path(temp)
        for name in ('src','reference','lean/scripts'):
            shutil.copytree(root/name,p/name,ignore=shutil.ignore_patterns('__pycache__'))
        (p/'native').mkdir()
        (p/'lean/logs').mkdir()
        (p/'lean/Graft').mkdir()
        run(p,'src/profiles.py')
        for stem in ('parameters','wallet'):
            name='result/'+stem+'.json'
            assert exact(json.loads((p/name).read_text()))==exact(json.loads((root/name).read_text())),name
        assert (root/'native/params.inc').read_bytes()==(p/'native/params.inc').read_bytes()
        for cmd in ('local_tables.py --cross-check','levels.py','level_constants.py','level_runs.py'):
            run(p,'lean/scripts/'+cmd)
        ns=sorted((p/'lean/Graft').glob('*.lean'))
        assert len(ns)>=9
        for f in ns:
            assert f.read_bytes()==(root/'lean/Graft'/f.name).read_bytes(),f.name
        print('Two certificates, the native table and',len(ns),'Lean data modules agree with a fresh generation.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('requires Python assertions')
    regen()
