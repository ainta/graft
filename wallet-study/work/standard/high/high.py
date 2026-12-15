"""Conditional 159-bit multi-user screen. Fixed 26-byte salt, explicit identifier,
and the sum of the three WOTS charges. The full 40-bit population suffices:
all the setup, guessing, and coverage terms increase with the population."""
from universal import *
from fractions import Fraction as F
@lru_cache(None)
def base(name,h):
    p=specs[name]
    x=json.load(open(here/('moments-'+name+'.json')))
    assert x['p']==json.loads(json.dumps(p))
    f,v=x['f'],x['v']
    k,j=min((coverage(h,Ra,(f,v[:j+1]))[-1],j) for j in range(1,len(v)))
    return p,(f,v[:j+1]),j,k
def highg(name,h,G):
    (_,u,r,L,c,e),levels,j,k=base(name,h)
    g=graph(h,u,r,L,c,e,Ra,G,levels)
    return dict(**g,tag=name,m=j,detached=True,salt_bits=208)
def search():
    rows=[]
    for name in ('s9','s5','t3','s7','s8','v0','v3','v9','s4'):
        for delta in ('','x1','x2'):
            for h in (24,25,26,27):
                seq=name+delta
                if not (here/f'moments-{seq}.json').exists():continue
                p,levels,j,k=base(seq,h)
                # target <=.32 * 2^-159 for coverage
                G=1<<(max(1,math.ceil((1<<159)*k*F(25,8)))-1).bit_length()
                if G>32768:continue
                try:g=highg(seq,h,G)
                except AssertionError:continue
                w=W(44,3000)
                a=(h-6)//2
                sections=((6,w),(h-6-a,w),(a,w))
                cs=cost(g,sections)
                c=charge(g,sections,tuple((i,159) for i,_ in MU))
                row=[seq,h,G,g['m'],round(bits(c['checks'][-1]['rate']),5),
                     cs['bytes']+15,cs['V']+1,math.ceil(cs['warm']+1),math.ceil(cs['cold']+1),cs['cache']]
                rows.append(row)
    return rows
if __name__=='__main__':
    for q in search():print(*q)
