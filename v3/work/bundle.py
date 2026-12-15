"""Assemble the review packet from an explicit list. No local builds or scratch files."""
from pathlib import Path
import hashlib,zipfile,shutil,os,sys,json
root=Path(__file__).resolve().parents[1]
out=root/'output'
source=[
'README.md','PROVENANCE.md','REPRODUCE.md','requirements.txt',
'output/GRAFT-160.html','output/pdf/GRAFT-160.pdf','output/GRAFT-160-TeX.zip',
'paper/article.py','paper/article.in','paper/GRAFT-160.tex','site','native','code','reference','vm','upstream','evm',
'roots/main.go','roots/go.mod','roots/go.sum',
'lean/README.md','lean/AUDIT-SCOPE.md','lean/Graft','lean/Graft.lean','lean/Audit.lean','lean/lean-toolchain',
'lean/Upstream','lean/lakefile.toml','lean/lake-manifest.json',
*['lean/scripts/'+n+'.py' for n in ('audit','levels','level_constants','level_runs','local_tables')],
*['lean/logs/'+s for s in ('build_clean.log','audit.log','build_status.txt','verified.txt')],
*['src/'+n for n in (
'catalogs','profiles.py','wallet.py','export.py','certificate.py','regenerate.py','linkage.py',
'fast_targets.py','evalbatch.py','exact.py','lean_levels.py','proofsearch.py','bench.sh','build.sh',
'runs.sh','report.py','summary.py','check.py','vector.sh','vector.py','search.sh','expand.py','terminals.py',
'termsweep.cpp','pair.cpp','leanrank.cpp','sift.py','gather.py','rank.py','siftlean.py')],
*['result/'+n for n in (
'parameters.json','wallet.json','bounds.json','test-a','test-b','test-c','timings.txt','timing.json','verification.csv','vector.json',
'compiler.txt','crosscheck-final.log','generation.log','replay.log','roots.log',
'frames','evm','evm.json','vm-a','vm-b','vm-c','vm-batch','vm-distinct-a','vm-distinct-b','vm-distinct-c','vm.json','distinct','legacy')]]
records={}
for item in source:
    p=root/item
    assert p.exists(),p
    for f in p.rglob('*') if p.is_dir() else [p]:
        rel=f.relative_to(root)
        if not f.is_file() or any(i.startswith('.') or i=='__pycache__' for i in rel.parts):continue
        if f.suffix in ('.pyc','.tmp','.o','.partial'):continue
        assert not f.is_symlink()
        data=f.read_bytes()
        if any(x in data for x in (b'/Users/',b'/private/var/',b'/home/ainta/',b'/tmp/')):
            raise ValueError(str(rel))
        records[str(rel)]=data
assert all('work/' not in k for k in records)
assert len([k for k in records if k.endswith('.proof')])==63
def pack(name,files):
    files=dict(sorted(files.items()))
    checks=''.join(f'{hashlib.sha256(data).hexdigest()}  {f}\n' for f,data in files.items())
    tmp=out/(name+'.part')
    target=out/(name+'.zip')
    with zipfile.ZipFile(tmp,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for k,data in {'SHA256SUMS':checks.encode(),**files}.items():
            item=zipfile.ZipInfo(name+'/'+k,date_time=(2026,12,14,23,59,0))
            item.external_attr=(0o100755 if k.endswith('.sh') else 0o100644)<<16
            z.writestr(item,data,zipfile.ZIP_DEFLATED)
    with zipfile.ZipFile(tmp) as z:
        assert z.testzip() is None
        assert len(z.infolist())==len(files)+1
    os.replace(tmp,target)
    print(target.name,len(files),target.stat().st_size,hashlib.sha256(target.read_bytes()).hexdigest())
pack('GRAFT-160-research',records)
compact={f:b for f,b in records.items() if f.startswith(('lean/','upstream/current/','upstream/LICENSE','reference/','src/catalogs/')) or f in ('requirements.txt','native/params.inc','upstream/sphincs.py','result/parameters.json','result/wallet.json','result/bounds.json') or f.startswith('src/') and f not in {'src/bench.sh','src/build.sh','src/runs.sh','src/report.py','src/summary.py','src/vector.sh','src/vector.py','src/check.py'}}
compact['README.md']=b'''# GRAFT-160 proof sources

Read [the Lean guide](lean/README.md) for build instructions. The [public claims](lean/Graft/FastTargets.lean) apply to the cached byte algorithms. The [proof inventory](lean/Audit.lean) and [scope note](lean/AUDIT-SCOPE.md) give a review path. The [saved report](lean/logs/verified.txt) summarizes a completed clean build.

The numerical inputs and source generators are provided alongside the Lean sources. The larger research package includes native benchmarks, EVM records, aggregation experiments, paper and interactive page.
'''
pack('GRAFT-160-Lean',compact)

