"""Summarize the shuffled, side-by-side measurements. No log is discarded."""
from choices import here,choice
from statistics import median,mean
from math import ceil
from collections import defaultdict
import csv,json
import sys
high="--high" in sys.argv
dual="--dual" in sys.argv
low="--low" in sys.argv
fixed="--fixed" in sys.argv
label="fixed" if fixed else "low" if low else "dual" if dual else "high" if high else "compare"
results=defaultdict(lambda:defaultdict(list))
for seed in [0,37,93]:
    data=list(csv.reader((here/f'build/{label}-{seed}.csv').open()))
    assert data[-1]==['done',str(seed),'80']
    for kind,off,idx,*x in data[:-1]:
        assert int(off)==seed
        ID=int(idx); vals=results[ID]; z=list(map(float,x))
        if kind=='setup':
            vals['KG_ms'].append(1000*z[1]);vals['fill_s'].append(z[3]);vals['kg_perms'].append(int(z[0]))
        elif kind=='sample':
            j,cost,sign,verify,size,v=z
            if ID<2: assert (size,v)==(6772,920)
            else:
                row=choice(ID)[3]
                assert (size,v)==(row['bytes'],row['V'])
                if ID>=228:assert cost==row['warm']
            vals['sign_ms'].append(1e3*sign);vals['verify_us'].append(1e6*verify)
            vals['sign_p'].append(cost);vals['size'].append(int(size));vals['V'].append(int(v))
        else:
            assert kind=='cold'
            i,nt,p,kg,elapsed=z
            if ID>=228:assert p==choice(ID)[3]['cold']
            vals['cold'+str(int(nt))+'_ms'].append(1e3*elapsed)
            vals['cold'+str(int(nt))+'_p'].append(int(p))
out={}
for i,values in sorted(results.items()):
    n=len(values['sign_ms']);assert n==240 and len(values['KG_ms'])==3
    if i:assert len(values['cold1_ms'])==len(values['cold8_ms'])==36
    row={k:round(median(v),4) for k,v in values.items()}
    row['sign_mean_perms']=round(mean(values['sign_p']),2)
    row['sign_p95_ms']=round(sorted(values['sign_ms'])[ceil(.95*n)-1],4)
    row['verify_p95_us']=round(sorted(values['verify_us'])[ceil(.95*n)-1],3)
    row['n']=n
    print(i,row)
    out[i]=row
assert len(out)==(11 if (dual or low or fixed) else 7 if high else 6)
(here/f'{label}.json').write_text(json.dumps(out,indent=2)+'\n')
