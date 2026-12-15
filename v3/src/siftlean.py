"""Re-rank the shortlist with exactly the moment bounds the GP5 Lean kernel can check."""
import math,os,sys,json,hashlib,time
from pathlib import Path
import numpy as np
import exact
from proofsearch import assess,ceil,U,rate,TIERS,propose
from certificate import card
from rank import wtable
root=Path(__file__).resolve().parents[1]
def dat(g):
 h,l,u,r,c,pos,e=g
 if min(pos)!=l:return False
 if h not in (22,23,24) or max(l,u)>6:return False
 return math.prod(x+1 for x in c)<4096 and sum(c)<32 and e<32
def estimate(g):
 p=card(g,21,46,11,3,181)
 path=root/'work'/'lean-cache'/('%s.json'%hashlib.sha256(json.dumps(g).encode()).hexdigest()[:18])
 if path.exists():return json.load(open(path))
 from dataclasses import asdict
 y=propose(asdict(p),dump=True)
 path.parent.mkdir(exist_ok=True,parents=True)
 path.write_text(json.dumps(y))
 return y
def test(g,rows):
 h,l,u,r,c,pos,e=g
 n=exact.population(c,e);D=(1<<(h+u))*((1<<l)*n)**r
 if D>=U:return []
 y=estimate(g)
 rates=y[4:9]
 res=[]
 for row in rows:
    size,ver,sg,a,i,z,b,j,T,_,kg,bits=map(int,row)
    DW=b**(z-j)*(b+1)**j
    if not (2**159<=DW<2**164):continue
    copies=U//DW
    tw=copies*wtable(z,b,j)[T]
    if tw<<20<U:continue
    bounds=[(2**(408-target)-rate(1<<k,copies,0))//(2**208) for k,target in TIERS.items()]
    mc=min(room*U//(K*D) for K,room in zip(rates,bounds))
    if mc<=0:continue
    G=max(1,U//((mc+1)*D)+1)
    M=U//(G*D)*D
    if M<<20<U:continue
    p=card(g,a,z,b,j,T);s=p.speeds()
    assert s['bytes']==size and s['verify']==ver and s['keygen']==kg
    cost=s['static']+ceil(U*(M+tw),M*tw)
    res.append([size,ver,cost,a,i,z,b,j,T,G,kg,bits])
 return res
def exercise(tag):
    geom=exact.load(tag)
    x=np.load(root/f'work/{tag}162.npy')
    marks=[(4000,650,122000),(4100,560,120000),(3800,600,195000),(4200,400,200000),(3700,460,406000),(4500,330,380000),(3250,720,740000),(4762,345,145000),(3500,410,690000)]
    ids=[]
    for s,v,t in marks:
        y=x[(x[:,0]<=s)&(x[:,1]<=v)&(x[:,2]<=t)]
        for r in y[np.argsort(y[:,2])]:
            i=int(r[4])
            if i not in ids and dat(geom(i)):ids.append(i)
    print('jobs',tag,len(ids),flush=True)
    scores=[]
    for count,i in enumerate(ids):
        scores.extend(test(geom(i),x[x[:,4]==i]))
        if count%8==0 or i==ids[-1]:
            print(tag,count,i,len(scores),flush=True)
            if scores:np.save(root/f'work/{tag}lean.npy',np.array(scores))
if __name__=='__main__':
    for tag in sys.argv[1:]:exercise(tag)
