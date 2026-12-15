"""Recheck the measurements and the public test vectors. Execute here with python3 -B report.py."""
import math,csv,statistics,json,sys,hashlib
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from choices import charge,choice,here,root,profiles
from independent import test
from recompute import moments,specs
from bank import bits
def med(rows,key):return statistics.median(float(x[key]) for x in rows)
def summarize(path):
    allrows=list(csv.DictReader(path.open()))
    buckets=defaultdict(list)
    for r in allrows:
        key=(int(r['id']),int(r['threads']),r['mode'])
        buckets[key].append(r)
    result=[]
    for (ident,nt,mode),block in sorted(buckets.items()):
        seed=mode=='seed'
        for k in ['setup_count','cache','size','verify']:
            assert len({r[k] for r in block})==1
        if ident<2:
            setup=(628748,643825664)[ident]
            assert (int(block[0]['size']),int(block[0]['verify']))==(6772,920)
            assert int(block[0]['setup_count'])==setup
            expected=0 if seed else (41140,41943020)[ident]
            title=['leanSPHINCS Standard','leanSPHINCS Automated'][ident]
        else:
            title,g,layers,arith=choice(ident)
            assert (int(block[0]['size']),int(block[0]['verify']))==(arith['bytes'],arith['V'])
            a=layers[-1][0];b=layers[1][0];z=layers[-1][1]['z']
            cut=b-5
            short=arith['upper']+(1<<a)*(4+(162*z+7)//8+(21<<(b-cut)))
            expected={'seed':0,'full':arith['cache'],'slice':short}[mode]
            if seed:
                assert int(block[0]['setup_count'])==arith['kg']
            else:
                assert min(int(r['sign_count']) for r in block)>=arith['static']+3
                if mode=='slice':
                    base=buckets[ident,nt,'full']
                    assert len(base)==len(block)
                    inc=((layers[1][1]['leaf']+1)<<cut)-2+(1<<(b-cut))-1
                    assert all((r['sample'],int(r['sign_count'])+inc)==(q['sample'],int(q['sign_count'])) for r,q in zip(base,block))
        assert int(block[0]['cache'])==expected
        total='first_us' if seed else 'sign_us'
        vals=[float(r[total]) for r in block]
        sig=round(med(block,'sign_us')/1000,5)
        row=dict(id=ident,profile=title,mode=mode,n=len(block),setup_workers=nt,verify_permutations=int(block[0]['verify']),
          bytes=int(block[0]['size']),cache_bytes=expected,setup_count=int(block[0]['setup_count']),
          setup_ms=round(med(block,'setup_us')/1000,5),sign_ms=sig,first_ms=round(med(block,'first_us')/1000,5) if seed else None,
          p95_first_or_sign_ms=round(sorted(vals)[math.ceil(.95*len(vals))-1]/1000,5),verify_us=round(med(block,'verify_us'),4))
        print(ident,nt,mode,len(block),row['setup_ms'],row['first_ms'] or row['sign_ms'],row['verify_us'],expected)
        result.append(row)
    return result
def details(ident):
    title,g,layers,a=choice(ident)
    q=charge(g,layers,((0,159),(10,159),(20,159),(30,159),(40,159)))
    w=layers[-1][1]
    assert g['R']==33981680 and a['bytes']==55+math.ceil(F(162*(g['labels']+g['h']+sum(x['z'] for _,x in layers)),8))
    graph={j:g[j] for j in ['h','u','r','L','c','e','N','D','R','grind','work','verify','labels','m']}
    detail=dict(name=title,graph=graph,table=g['tag'],sections=[dict(height=n,**{k:y[k] for k in ['z','base','long','T']}) for n,y in layers],
         costs_ceil={k:math.ceil(v) for k,v in a.items()},sites=q['sites'],numeric_tests=[])
    assert q['sites']+(((1<<layers[-1][0])+4)<<32)+2048<(1<<47)
    # These are tests of a proposed generalization, not a proof of that reduction.
    for testrow in q['checks']:
        d,b=testrow['d'],testrow['b']
        prob=testrow['rate']
        assert (1<<b)*prob<1
        detail['numeric_tests'].append(dict(log_users=d,target=b,bits=round(bits(prob),6),numerator=prob.numerator,denominator=prob.denominator,
          fractions={k:float(v*(1<<b)) for k,v in testrow['terms'].items()}))
    return detail
def fullcheck(ids,runs,details):
    for key in {x['table'] for x in details.values()}:
        mm=json.loads((here/('moments-'+key+'.json')).read_text())
        assert moments(specs[key],True)==(mm['f'],mm['v'])
        print(key,'recomputed first and second moments')
    for k in sorted(ids):
        if k>1:
            data=(runs/f'{k}.raw').read_bytes()
            size=details[str(k)]['costs_ceil']['bytes']
            assert data[80:80+size]==(runs/f'{k}-1.vec').read_bytes()==(runs/f'{k}-10.vec').read_bytes()
            test(k,runs/f'{k}.raw',rebuild=True)
    sys.path.insert(0,str(root/'upstream'))
    import sphincs as ls
    for k in [0,1]:
        path=runs/f'{k}.raw'
        if k not in ids:continue
        d=path.read_bytes(); length=ls.SIG+80
        assert d and len(d)%length==0
        for i in range(0,len(d),length):
            v=d[i:i+length]
            assert ls.verify(v[:40],v[40:80],v[80:])
        print(k,len(d)//length,'upstream leanSPHINCS vectors verified',hashlib.sha256(d).hexdigest(),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Please run without Python -O.')
    runs=here/'runs'
    data=summarize(runs/'records.csv')
    ids={r['id'] for r in data}
    calc={str(k):details(k) for k in sorted(ids) if k>1}
    if '--quick' not in sys.argv:fullcheck(ids,runs,calc)
    (runs/'summary.json').write_text(json.dumps(dict(medians=data,candidates=calc),indent=2)+'\n')

