"""Run real aggregate and proof verification for all specified guests.
Run with the fixture/signature jobs stopped for comparative measurements.
"""
from pathlib import Path
import subprocess,os,sys,csv,hashlib
import re, json
here=Path(__file__).resolve().parent
root=here.parent
def test(id,n,repeat=3,group='smoke',source='raw',save=True,threads=10):
    batch={'raw':root/'data/eth'/f'p{id}.raw','frame':root/'data/eth'/'batches'/f'{id}.bin.frame'}[source]
    assert source in ('raw','frame') and 0 < n <= (40 if source=='raw' else 64)
    assert re.fullmatch('[A-Za-z0-9_-]+',group)
    out=root/'build'/group
    out.mkdir(parents=True,exist_ok=True)
    path=out/f'n{n}_p{id}'
    e=dict(os.environ,GRAFT_ID=str(id),MATCHED_BATCH=str(batch),RUST_BACKTRACE='1')
    if save:e['MATCHED_SAVE']=str(path)
    args=[str(here/'pilot/target/release/leanvm-bench'),'--prover','experimental','aggregate','--sphincs',str(n),'--log-inv-rate','1','--repeat',str(repeat),'--threads',str(threads)]
    raw=subprocess.run(args,cwd=here/'pilot',env=e,capture_output=True)
    output=raw.stdout.decode()+'\n'+raw.stderr.decode()
    path.with_suffix('.log').write_text(output)
    if raw.returncode:raise RuntimeError((id,n,output[:400]))
    line=next(x for x in output.split('\n') if x.startswith('matched:'))
    print(id,line,flush=True)
    fields=dict(re.findall(r"(\w+)=([0-9.]+)",line))
    assert 'binding=ok' in line
    row=dict(profile=id,**{k:float(v) if '.' in v else int(v) for k,v in fields.items()},repeat=repeat,threads=threads,source=source)
    row.update(tables=json.loads(line.split('tables=')[1].split(' binding')[0]),guest_hash=hashlib.sha256((here/'pilot/guests'/('lean_ethereum.py' if id==0 else f'gp3_{id}.py')).read_bytes()).hexdigest())
    if save:
        for ext in ('proof','claims'):
            row[ext+'_sha256']=hashlib.sha256(path.with_suffix('.'+ext).read_bytes()).hexdigest()
    path.with_suffix('.json').write_text(json.dumps(row,indent=2)+'\n')
    return row
if __name__=='__main__':
    group,source,n,repeat,*seq=sys.argv[1:]
    for id in seq:test(int(id),int(n),int(repeat),group,source)

