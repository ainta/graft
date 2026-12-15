"""Assemble a single portable TeX source from the paper and archived records."""
from pathlib import Path
from fractions import Fraction
import sys, json, re, hashlib
here=Path(__file__).resolve().parent
root=here.parent
sys.path[:0]=[str(root/'site'),str(root/'src')]
from build import dataset
from proofsearch import rate
from fast_targets import data
R=dataset()['profile']
C={x['id']:x['certificate'] for x in data()}
L=root/'lean/Graft'
inventory='\n'.join((L/f'{s}.lean').read_text() for s in ('SignMode','Relay','Wallet'))
def coeff(i,nb,b):
    name=('many_p%d_%d'%(i,nb)) if nb else ('single_p%d'%i)
    t=inventory.split('theorem '+name+' :',1)[1].split('parameters_p'+str(i),1)[0]
    k,c=map(int,re.search(r'\(k := (\d+)\) \(c := (\d+)\)',t).groups())
    g=C[i]
    tau=Fraction(int(g['message_limit'],16),2**256)
    assert c>=tau*k
    bound=rate(1<<nb,(1<<256)//g['wots_domain'],c)
    assert bound<<b<=2**408
    return k,c,Fraction(bound,2**(408-b))
def rows(label,func,ids=None):
    ids=ids or list(R)
    lines=[]
    for j in ids:
        if j==1 or (j==71 and 1 not in ids):lines.append(r'\midrule')
        v=R[j]
        name=v['name'] if j>1 else ('leanSPHINCS (A)' if not j else 'leanSPHINCS (S)')
        a=func(j,v)
        if a is not None:lines.append(' & '.join(map(str,([name] if label else [])+a))+r' \\')
    return '\n'.join(lines)
ids=[0,61,62,63,64,65,67,68,1,71,72,77]
def param(j,v):
    p=v["params"]
    return [j,p['h'],p['h']-p['a'],p['u'],p['L'],p['r'],r'\texttt{'+''.join(map(str,p['c'][:p['L']]))+'|'+''.join(map(str,p['c'][p['L']:]))+'}',p['e'],C[j]['word_count'],f"{v['grind']:,}",p['z'],p['base'],p['long'],p['T']]
def perf(j,v):
    gen=v['generation_s']
    sign=v['sign_ms']
    vector=v['vector']
    return [f"{v['bytes']:,}",f"{v['keygen']:,}",f"{v['ideal']:,}",v['verify_perm'],
        f"{gen['p50']:.3f}",f"{sign['p50']:.2f}",f"{sign['p95']:.2f}",
        f"{vector['scalar_us']['p50']:.1f}",f"{vector['paired_us']['p50']:.1f}"]
def numbers():
    d={}
    for j,a in C.items():
        d[j]=[]
        for t in a['checks']:
            k,b=t['log_users'],t['target']
            x,y,z=coeff(j,k,b)
            d[j].append(dict(logUsers=k,bits=b,coverageNumerator=x,filteredNumerator=y,
                fractionNumerator=z.numerator,fractionDenominator=z.denominator,utilization=float(z)))
    return d
def build():
    raw=(here/'article.in').read_text()
    items=dict(PARAM=rows(1,param,list(C)),PERF=rows(1,perf,ids))
    for k,v in items.items():
        assert raw.count('[['+k+']]')==1,k
        raw=raw.replace('[['+k+']]',v)
    assert not re.search(r'\[\[[A-Z]+\]\]',raw)
    return raw
if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    out=root/'result/bounds.json'
    d=json.dumps(numbers(),indent=2)+'\n'
    tex=here/'GRAFT-160.tex'
    src=build()
    for p,s in [(out,d),(tex,src)]:
        if '--check' in sys.argv:
            assert p.read_text()==s,p
        else:p.write_text(s)
        print(p.name,hashlib.sha256(s.encode()).hexdigest())

