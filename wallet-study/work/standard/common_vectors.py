"""Check common raw records between the two C++ runs, including the first assembled message."""
from pathlib import Path
from hashlib import sha256
import csv
here=Path(__file__).resolve().parent
outside=here.parent/'astra-standard'/'build'
if not __debug__:raise SystemExit("Use python3 without -O")
seen=0
for sub in ('single','portable','high'):
    folder=here/sub/'runs'
    index={x['id']:int(x['size']) for x in csv.DictReader((folder/'records.csv').open())}
    for name,n in sorted(index.items()):
        if int(name)<2:continue
        fixture=outside/(name+'.raw')
        if not fixture.is_file():
            assert name=='200'
            continue
        r=(folder/(name+'.raw')).read_bytes()
        k=n+80
        assert len(r)==16*k
        original=fixture.read_bytes()
        assert original.startswith(r) and len(original)%k==0
        seen+=16
        if sub!='single':
            reply=(outside/f'demo-{name}.sig').read_bytes()
            assert r[80:k]==reply
        print(sub,name,16,sha256(r).hexdigest())
assert seen>=160
print('Cross-run records checked:',seen)

