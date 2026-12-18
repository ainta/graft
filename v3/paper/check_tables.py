"""Recompute the two manuscript rows from the checked per-occupancy constants."""
import json
import re
import sys
from fractions import Fraction as F
from math import factorial, log2, ceil
from pathlib import Path

root = Path(__file__).resolve().parents[1]
base = root/'lean/Graft'
scale = 1 << 336
J = 1 << 256
L, m = 72, 44

def read(name, field):
    rows = json.loads((root/'result'/name).read_text())['profiles']
    return next(row['certificate'] for row in rows if row['id'] == field)

def vector(name):
    text = (base/'LevelConstants.lean').read_text().split('def '+name+' (i : Nat) : Nat :=',1)[1]
    return json.loads(text[:text.index('[i]?')])

def upper(x):
    value = ceil(100000*x)
    return f'{value//100000}.{value%100000:05d}'

def bits(x):
    return round(log2(x.numerator)-log2(x.denominator), 4)

def compute(i, src, first, second):
    c = read(src,i)
    par = c['params']
    assert par['c']==[0,1,1,1,1,2] and par['T']==133 and par['bits']==162
    h = par['h']
    R,B = c['requests'], 1<<h
    d = 64*(R-L)//B
    P = [ceil(F(scale * R**s * 8192**d, B**s * factorial(s) * 8321**d)) for s in range(L+1)]
    tail = ceil(F(scale * R**(L+1) * B * (L+2), B**(L+1) * factorial(L+1) * (B*(L+2)-R)))
    def total(values, start, stop, remainder):
        return F(sum(P[s]*values[s] for s in range(start,stop))+remainder*scale, scale**2)
    mu = total(first, 0, L+1, tail)
    delta = total(first, m+1, L+1, tail)
    nu = total(second, 0, m+1, 0)
    domain = B*16*(32*11)**19
    tau = F(domain*(J//(c['grind']*domain)), J)
    assert tau == F(int(c['message_limit'],16),J)
    count = [1]
    for limit in [6]*13+[7]*41:
        count = [sum(count[max(0,v-limit):v+1]) for v in range(len(count)+limit)]
    assert count[133]==c['wots_words'] and count[133]>2**128
    eta = F(J//(7**13*8**41),J)
    success = eta*count[133]
    assert min(tau, success) >= F(1,2**20)
    a = par['a']
    b = h-a
    cost = 1+2**b*113645+(2**b-1)+9+365-133+c['speeds']['repairs']
    assert cost==c['speeds']['static']
    t1,t2=ceil(F(69315*987,100000)/tau),ceil(F(69315*498,100000)/success)
    print('Profile',i,'log2(tau, mu, nu/B, delta)',*[bits(v) for v in (tau,mu,nu/B,delta)])
    print('Static, expected (ceiling), trial ceilings, high probability limit',cost,
          ceil(cost+1/tau+1/success),t1,t2,cost+t1+t2)
    rows = json.loads((root/'result/bounds.json').read_text())[str(i)]
    for row in rows:
        n,t = row['logUsers'],row['bits']
        U=2**n
        k = F(row['coverageNumerator'],2**200)
        if U==1:
            assert mu<=k
        else:
            assert k>U*delta and (k-U*delta)**2>=U*(nu/B+mu**2)
        covered=F(row['filteredNumerator'],2**200)
        assert tau*k<=covered
        other = (F(2**80,2**256) + F(2**80,2**152)*(F(2**46,2**162)+F(2**23,2**128))
                 + U*(F(1,2**256)+F(1,2**192)) + (1+F(2**80,2**152))*(F(1,2**161)+eta)
                 + F(1,2**200))
        total_fraction = (covered+other)*2**t
        assert total_fraction == F(row['fractionNumerator'],row['fractionDenominator']) <= 1
        print(n,t,upper(covered*2**t),upper(other*2**t),upper(total_fraction))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    u,v=vector('uP67'),vector('vP67')
    assert len(u)==L+1 and len(v)==m+1
    if '--recompute' in sys.argv:
        sys.path.insert(0,str(root/'lean/scripts'))
        from levels import tables,compress,single,pair
        A=tables((0,1,1,1,1,2),2,5)
        rows=compress(A,5)
        assert u==[single(s,19,32,11,16,A) for s in range(L+1)]
        assert v==[pair(s,19,32,11,16,rows) for s in range(m+1)]
    compute(77,'wallet.json',u,v)
    compute(68,'parameters.json',u,v)
