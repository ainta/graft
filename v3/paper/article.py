"""Recreate the manuscript bounds from the public Lean theorem applications."""
from pathlib import Path
from fractions import Fraction
import sys, json, re, hashlib
here=Path(__file__).resolve().parent
root=here.parent
sys.path.insert(0,str(root/'src'))
from proofsearch import rate
from fast_targets import data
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
if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    out=root/'result/bounds.json'
    d=json.dumps(numbers(),indent=2)+'\n'
    if '--check' in sys.argv:
        assert out.read_text()==d, out
    else:
        out.write_text(d)
    print(out.name,hashlib.sha256(d.encode()).hexdigest())
