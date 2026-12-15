"""Verify the exact exported theorem set and Lean's reported axioms."""
from pathlib import Path
import re,sys,subprocess
root=Path(__file__).resolve().parents[1]
names=[f"p{i}" for i in (61,62,63,64,65,67,68,71,72,77)]
expected=set()
for p in names:
    for ns in ('Current','Wire','Fast'):
        terms=[f'single_{p}',*(f'many_{p}_{k}' for k in (10,20,30,40)),f'all_{p}']
        if ns=='Wire':terms.extend([f'correct_{p}',f'sizes_{p}',f'cost_{p}'])
        if ns=='Fast':terms.extend(f'{v}_{p}' for v in ('trials','sizes','fixed','signing','comparison','correct'))
        expected.update(f"Graft.{ns}.{t}" for t in terms)
allowed={'propext','Classical.choice','Quot.sound'}
if __name__=='__main__':
    if len(sys.argv)>1:
        data=Path(sys.argv[1]).read_text()
    else:
        check=subprocess.run(['lake','env','lean','-j1','Audit.lean'],cwd=root,text=True,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        data=check.stdout
        print(data,end='')
        check.check_returncode()
    if re.search(r'(^|\s)error:|\bsorryAx\b',data):
        raise SystemExit('Lean reported errors or sorryAx')
    results=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",data,re.M)
    seen={n for n,_ in results}
    if len(results)!=len(expected) or seen!=expected:
        raise SystemExit(f'Expected {len(expected)} results, found {len(results)}. Difference: {sorted(expected^seen)}')
    used=set()
    for n,a in results:
        axioms={x.strip() for x in a.split(',') if x.strip()}
        if not axioms<=allowed:raise SystemExit(f'Unexpected axioms for {n}: {sorted(axioms-allowed)}')
        used.update(axioms)
    print(f"{len(expected)} declarations checked. Axioms in their transitive dependencies: {', '.join(sorted(used))}.")
