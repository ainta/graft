"""Check the deterministic batch from the native implementations independently.
The scalar GRAFT signer reuses the authenticated upper path to skip the costly top tree.
"""
import json,sys,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'reference'),str(ROOT)]
from gp5 import Reference,unpack,read_parameters,H,X
from upstream import sphincs

def sample(i):
    return bytes(range(36))+(0x24252627^i).to_bytes(4,'big')

def check(folder,profiles,full):
    for j in sorted([int(f.stem[1:]) for f in folder.glob('p*.raw')]):
        prefix=folder/f'p{j}'
        pk=prefix.with_suffix('.pk').read_bytes()
        first=prefix.with_suffix('.sig').read_bytes()
        batch=prefix.with_suffix('.raw').read_bytes()
        if j>1:
            p=read_parameters(profiles[j])
            ref=Reference(p,pk)
            verify=ref.verify
            n=p.size
        else:
            n=sphincs.SIG
            verify=lambda m,s:sphincs.verify(pk,m,s)
        assert len(pk)==40 and len(first)==n and len(batch)%(80+n)==0
        records=len(batch)//(80+n)
        assert records>0
        for i in range(records):
            start=(80+n)*i
            key=batch[start:start+40]
            msg=batch[start+40:start+80]
            sig=batch[start+80:start+80+n]
            assert key==pk and msg==sample(i) and verify(msg,sig),(j,i)
            if i==0:
                assert first==sig
                if j<=1:
                    # First check used the unmodified upstream Python Keccak.
                    # Accelerate only the primitives in the remaining tests.
                    sphincs.keccak256=H
                    sphincs.shake256=X
                elif full:
                    seed=bytes(range(32))
                    auth=unpack(sig[32:],p.labels,p.bits)[-p.a:]
                    assert ref.sign(seed,msg,public_path=auth)==sig
                assert not verify(sample(i+1000),sig)
                assert not verify(msg,sig[:-1]) and not verify(msg,sig+b'\x00')
                for off in (0,23,24,27,28,31,32,len(sig)//2,-1):
                    changed=bytearray(sig)
                    changed[off]^=1
                    assert not verify(msg,bytes(changed)),(j,off)
        print(j,records,'verified',n,'bytes',hashlib.sha256(batch).hexdigest(),
              'sign + verify' if j>1 and full else 'verify',flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    profiles={x['id']:x for f in ('parameters','wallet') for x in json.load(open(ROOT/f'result/{f}.json'))['profiles']}
    check(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'result/test-a',profiles,'--sign' in sys.argv)

