"""The regular cache experiment with the independent two-graph implementation."""
from pathlib import Path
import sys, json
here=Path(__file__).resolve().parent
base=here.parent.parent/'astra-standard'
runs=here/'runs'
sys.path[:0]=[str(base),str(here.parent/'high')]
from choices import choice
from independent import test
from importlib.util import spec_from_file_location, module_from_spec
def local(which):
    spec=spec_from_file_location('cache_'+which,here.parent/'high'/(which+'.py'))
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
report=local('report')
relay=local('relay')
if not __debug__:raise SystemExit('Do not run with -O')
data=report.summarize(runs/'records.csv')
ids=sorted({r['id'] for r in data if r['id']>1})
assert ids
for i in ids:
    fn=runs/f'{i}.raw'
    buf=fn.read_bytes()
    sz=choice(i)[-1]['bytes']
    assert len(buf)==16*(sz+80) and (base/'build'/fn.name).read_bytes().startswith(buf)
    assert buf[80:80+sz]==(runs/f'{i}-1.vec').read_bytes()==(runs/f'{i}-10.vec').read_bytes()
    if '--quick' not in sys.argv:test(i,fn,rebuild=True)
    relay.here=here
    relay.replay(i)
if '--quick' not in sys.argv:
    report.fullcheck({0,1},runs,{})
(runs/'summary.json').write_text(json.dumps(data,indent=2)+'\n')
