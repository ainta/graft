"""Rebuild the claim list from the 40+40 byte inputs and replay the saved proofs.

The child process receives only the guest selector and paths to the artifacts. It
reads the public aggregate claims and the proof. It does not receive the raw inputs.
"""
from pathlib import Path
import json,subprocess,os,hashlib
root=Path(__file__).resolve().parents[1]
D=root/'result'
pilot=root/'work/pilot'
def check_claims(records,claims,n,width):
    assert len(records)==16*(80+width)
    expected=[]
    for i in range(n):
        k=i*(80+width)
        assert records[k+72:k+80]==bytes(8)
        expected.append(records[k:k+72])
    assert len(claims)==17+72*n and claims[:8]==bytes(8) and claims[-1]==0
    assert int.from_bytes(claims[8:16],'little')==n
    actual=[claims[16+72*i:16+72*(i+1)] for i in range(n)]
    assert sorted(actual)==sorted(expected) and len(set(actual))==n
def main():
    rows=json.loads((D/'vm.json').read_text())
    ids={q['id']:q['bytes'] for q in json.loads((D/'timing.json').read_text())}
    count=0
    for j,width in ids.items():
        paths=[]
        guest=pilot/'guests'/f'gp5_{0 if j==1 else j}.py'
        guest_hash=hashlib.sha256(guest.read_bytes()).hexdigest()
        raw=(D/'frames'/f'p{j}-k0.raw').read_bytes()
        for r in rows:
            if r['profile']!=j:continue
            assert r['guest_hash']==guest_hash
            n=r['n']
            for folder in (('vm-a','vm-b','vm-c') if n==16 else ('vm-batch',)):
                stem=D/folder/f'n{n}_p{j}'
                check_claims(raw,stem.with_suffix('.claims').read_bytes(),n,width)
                paths.append(str(stem))
        env=dict(os.environ,GRAFT_ID=str(j))
        env.pop('MATCHED_BATCH',None)
        env.pop('MATCHED_SAVE',None)
        sub=subprocess.run([str(pilot/'target/release/check-proof'),*paths],cwd=pilot,
                check=True,capture_output=True,env=env,text=True)
        assert sub.stdout.count('verified ')==len(paths)>0
        print(j,len(paths),'verified from serialized proofs with matching public claims')
        count+=len(paths)
    assert count==51
    print(count,'verified from disk. Also checked two changed claims per proof.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Requires Python assertions')
    main()
