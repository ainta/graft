"""A quota is a point on a single fixed key's security curve.
Only the binomial weights change. No modification to the wire encoding.
All comparisons here use fractions and integer square-root rounding.
"""
from choices import *
from functools import lru_cache
def bound(i,R,saltmode='unique',external=None,mu=40):
    title,g,sections,c=choice(i)
    if external is None:
        p,(f,v),_,_=data(g['tag'],8)
    else: f,v=external
    assert 0<len(v)<=len(f) and len(f)<R and R<1<<32
    g=dict(g)
    g['cover']=[v/g['trials'] for v in coverage(g['h'],R,(f,v))]
    # Compute the paper-style envelope at the original parameters, but
    # defer the bit check until after adjusting the salt-guess term.
    js=(0,10,20,30,40)
    result=charge(g,sections,tuple((d,1) for d in js))
    records=[]
    for item in result['checks']:
        d=item['d'];u=1<<d
        if saltmode=='unique':
            # Separate bad setup event: same 256-bit (P,marker). Otherwise
            # a route trial matches at most one user. The setup cost is
            # included unconditionally by charge(). No conditioning on salts.
            x=F(1,1<<192)
        elif saltmode=='26B':x=F(u,1<<208)
        elif saltmode=='paper':x=F(u,1<<192)
        else:raise ValueError(saltmode)
        terms=dict(item['terms']);terms['guess']=F(u,J)+x
        val=sum(terms.values())
        b=max(0,val.denominator.bit_length()-val.numerator.bit_length())
        while b and val*(1<<b)>1:b-=1
        while val*(1<<(b+1))<=1:b+=1
        assert val*(1<<b)<=1 and val*(1<<(b+1))>1
        records.append(dict(log_users=d,rate=val,exponent=b,bits=bits(val),terms=terms))
    return records
def table():
    rows={}
    for i in (196,197,198,202):
        result={}
        for R in (130687,1<<20,1<<21,1<<22,1<<23,1<<24,33981680):
            r={mode:bound(i,R,mode) for mode in ['paper','unique','26B']}
            if R in (130687,33981680):
                assert all(a['exponent']>=b for a,(_,b) in zip(r['paper'],MU))
            if R==130687:
                assert r['unique'][-1]['exponent']>=159 and r['26B'][-1]['exponent']>=159
            print(i,R,*(round(v['bits'],4) for v in r['unique']),round(r['paper'][-1]['bits'],4),round(r['26B'][-1]['bits'],4))
            result[R]=r
        rows[i]=result
    (here/'lifetime.json').write_text(json.dumps(rows,default=lambda v:[v.numerator,v.denominator])+'\n')
if __name__=='__main__':table()
