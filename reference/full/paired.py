"""Reproduce the interleaved native GP4 and FIPS 205 timing study.

Run in a directory containing compiled gs and slh. Output path must be new.
The median across the three run means is used for each time metric.
"""
from pathlib import Path
import subprocess,sys,statistics,json,platform,os,hashlib,math
from statistics import median,fmean
def schedule(output,gs='./gs',slh='./slh'):
    order=[['128s',41,36,37,'128f'],['128f',37,41,36,'128s'],[36,'128s',37,'128f',41]]
    output.mkdir(parents=True,exist_ok=False)
    metadata=dict(systems=platform.platform(),cpu_count=os.cpu_count(),orders=order,sign_workers=10,verify_workers=1,keygen_workers=10,verify_repeats=20,n=40)
    for field in ['machdep.cpu.brand_string','hw.perflevel0.physicalcpu','hw.perflevel1.physicalcpu','hw.memsize']:
        v=subprocess.run(['sysctl','-n',field],capture_output=True,text=True)
        if v.returncode==0:metadata[field]=v.stdout.strip()
    (output/'settings.json').write_text(json.dumps(metadata,indent=2)+'\n')
    print('Host',metadata,flush=True)
    sums={}
    for run,algos in enumerate(order,1):
        directory=output/f'round{run}';directory.mkdir()
        for algo in algos:
            tag=f'p{algo}' if isinstance(algo,int) else algo
            stem=directory/tag
            cmd=[gs,'bench',str(algo),'10','10','40','20',str(stem)] if isinstance(algo,int) else [slh,algo,'10','0','40','20',str(stem)]
            with stem.with_suffix('.log').open('w') as f:subprocess.run(cmd,stdout=f,check=True)
            lines=[z.split() for z in stem.with_suffix('.log').read_text().splitlines()]
            assert len(lines)==41 and all(z[:2]==['sample','10'] for z in lines[1:])
            for ext in ['pk','sig']+(['raw'] if isinstance(algo,int) else []):
                p=stem.with_suffix('.'+ext)
                h=hashlib.sha256(p.read_bytes()).hexdigest()
                assert sums.setdefault(p.name,h)==h
            a=[float(x[3])*1e3 for x in lines[1:]]
            b=[float(x[6])*1e6 for x in lines[1:]]
            print(run,tag,lines[1][9],'bytes',round(float(lines[0][2]),3),'s',round(fmean(a),3),'ms p95',round(sorted(a)[37],3),'ms',round(fmean(b),2),'us',flush=True)
    (output/'digests.json').write_text(json.dumps(sums,indent=2)+'\n')
    return output
if __name__=='__main__':schedule(Path(sys.argv[1]),*sys.argv[2:])
