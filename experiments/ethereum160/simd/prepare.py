#!/usr/bin/env python3
"""Rebuild the original and vectorized source trees without changing the paper artifacts."""
import hashlib,shutil,subprocess
from pathlib import Path

root=Path(__file__).resolve().parent
repo=root.parents[2]
stage=root/'build'/'run'
stage.mkdir(exist_ok=True,parents=True)
files={v[66:]:v[:64] for v in (root/'SHA256SUMS').read_text().splitlines()}

def put(src,dst):
    out=stage/dst
    out.parent.mkdir(exist_ok=True,parents=True)
    shutil.copy2(src,out)

for name in files:
    if name.startswith('ref/'):
        put(repo/name[4:],name)
        put(repo/name[4:],name[4:])
    elif (root/name).is_file():
        put(root/name,name)
subprocess.run(['patch','-s','-f','-p1','-i',str(root/'wallet.patch')],cwd=stage,check=True)
for path,digest in files.items():
    if hashlib.sha256((stage/path).read_bytes()).hexdigest()!=digest:
        raise ValueError('Unexpected source '+path)
put(root/'SHA256SUMS','SHA256SUMS')
put(root/'validate.py','validate.py')
for path in ['reference/gp5.py','reference/params.py','upstream/sphincs.py','upstream/LICENSE-MIT','upstream/COMMIT','result/wallet.json']:
    put(repo/'wallet-study'/path,'check/'+Path(path).name)
print('Reconstructed',len(files),'checked inputs in',stage)
