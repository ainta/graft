"""Fresh directed first and second moments, using paper's small-state recurrence.
No precomputed rates are consumed. Store moment vectors only in this folder."""
from pathlib import Path
import json,sys,time,math
from bank import coverage,bits,root
sys.path.insert(0,str(root/'lean/scripts'))
import levels
from local_tables import cross_check
here=Path(__file__).resolve().parent
specs={
 's0':(15,5,24,4,(0,1,2,3,4),4),
 'b0':(15,6,16,5,(1,1,2,2,2,3),4),
 's1':(16,6,21,4,(1,2,3,2,4),5),
 's2':(16,3,22,4,(0,2,2,3,5),5),
 's3':(16,6,22,4,(1,2,2,2,3),4),
 's4':(16,6,22,4,(0,1,2,2,4),4),
 's5':(16,4,23,4,(0,1,2,2,3),3),
 's6':(16,4,23,4,(1,2,2,2,3),4),
 's7':(16,5,23,4,(1,2,2,2,2),4),
 's8':(16,5,24,4,(1,2,2,1,2),3),
 's9':(16,4,25,4,(0,1,2,1,2),2),
 's10':(16,6,23,4,(0,1,1,2,3),3),
 'a1':(15,4,25,4,(0,1,2,3,3),4),
 'a2':(15,3,19,5,(1,1,2,1,1,1),3),
 'a3':(15,5,17,5,(1,2,2,2,1,2),4),
 'a4':(15,6,17,5,(1,1,2,2,1,2),3),
 'a5':(15,5,18,5,(1,1,2,2,1,1),3),
 'a6':(15,6,24,4,(0,2,2,3,3),4),
 't1':(17,2,22,4,(0,1,2,2,3),3),
 't2':(17,3,22,4,(1,1,1,2,3),3),
 't3':(17,3,25,4,(1,1,1,1,1),2),
 'v0':(16,3,21,4,(0,0,1,1,4,4),4),
 'v1':(16,3,21,4,(0,0,1,1,3,4),4),
 'v2':(16,4,19,4,(0,0,0,1,3,3,3),4),
 'v3':(16,3,20,4,(0,0,0,1,3,3,3),3),
 'v4':(16,3,20,4,(0,0,0,0,4,4,4),4),
 'v5':(16,3,19,4,(0,0,0,1,3,3,4),4),
 'v6':(16,4,19,4,(0,0,0,1,3,3,4),4),
 'v7':(15,5,21,4,(0,0,1,1,5,5),5),
 'v8':(16,4,21,4,(0,0,1,1,3,3),4),
 'v9':(16,4,20,4,(0,0,0,1,3,3,3),3),
 'v10':(16,4,20,4,(0,0,0,0,3,3,3),3),
 'v11':(16,4,19,4,(0,0,0,0,3,3,3),3),
 'v12':(16,4,19,4,(0,0,0,0,4,4,4),4),
 'v13':(16,2,20,4,(0,0,0,0,4,4,4),4),
 'v14':(16,2,21,4,(0,0,0,1,2,3,3),3),
 'v15':(15,3,19,4,(0,0,0,1,4,4,4),4),
}
# Extra layers let us evaluate the 159-bit multi-user regime.
specs.update({f'{k}x{d}':(h,u,r+d,L,c,e) for k,(h,u,r,L,c,e) in list(specs.items())
              if k in ('v0','v3','v9','s9','s5','s4','s7','s8','t3') for d in (1,2,3,4)})
def moments(p,check=False):
    h,u,r,L,c,e=p
    O=1<<u; t=1<<L
    n=levels.count(c,e)
    assert sum(c)<32 and math.prod(x+1 for x in c)**2<1<<24
    T=levels.tables(c,e,L)
    if check:cross_check(c,e,L,T)
    rows=levels.compress(T,L)
    ell={14:94,15:72,16:58,17:50}[h]
    m={14:56,15:50,16:42,17:35}[h]
    f=[levels.single(s,r,t,n,O,T) for s in range(ell+1)]
    v=[levels.pair(s,r,t,n,O,rows) for s in range(m+1)]
    assert f[0]==v[0]==0 and f[1]==levels.ceil(levels.D,O*(t*n)**r)
    return f,v
def best(p,f,v):
    h,u,r,L,c,e=p
    allbest=[]
    for delta,R,b0 in [(0,130687,140),(8,33981680,144)]:
        values=[]
        for j in range(1,len(v)):
            k=coverage(h+delta,R,(f,v[:j+1]))
            opt=max(1,(1<<161)*k[0],(1<<b0)*k[-1])
            values.append((opt,j,k))
        opt,j,k=min(values)
        allbest.append((j,math.ceil(opt),[round(bits(z),3) for z in k]))
    return allbest
def run(name,check=False):
    a=time.monotonic()
    p=specs[name]
    f,v=moments(p,check)
    if name in ('s0','b0'):
        F,V=json.load(open(root/'lean/logs/levels.json'))['P62' if name=='s0' else 'P63']
        assert F==f and V==v[:len(V)]
    q=best(p,f,v)
    with open(here/('moments-'+name+'.json'),'w') as s:json.dump(dict(name=name,p=p,f=f,v=v),s)
    print(name,*p,q,'time',round(time.monotonic()-a,3),flush=True)
if __name__=='__main__':
    for name in list(filter(lambda s:s!='--cross',sys.argv[1:])) or list(specs):
        run(name,'--cross' in sys.argv)
