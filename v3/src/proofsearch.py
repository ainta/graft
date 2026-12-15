"""Match the proof table sizes and the rateNum integer inequality in lean/Graft/Numeric.lean."""
from lean_levels import propose,root,ceil
from pathlib import Path
from math import prod
import json,sys
TIERS={0:159,10:155,20:151,30:147,40:144}
U=1<<256
def rate(u,w,c):
  return 2**80 * (2**152 + (2**46 * 2**94 + 2**23 * 2**128)) + (u * 2**152 + u * 2**216 + (2**152 + 2**80)*(2*2**94+w)) + (c+1)*2**208
def assess(z,key=''):
    p=z['params'];D=z['challenge_domain']; W=z['wots_domain']
    cache=root/'work'/('proof'+key+'.json')
    if key and cache.exists() and (x:=json.load(open(cache)))['p']==p:
        y=x['y']
    else:
        y=propose(p,dump=True)
        if key:cache.write_text(json.dumps(dict(p=p,y=y)))
    L,m,A,B,*rows=y
    K=rows[:5]; copies=U//W
    constraints=[]
    for (n,b),k in zip(TIERS.items(),K):
        room=(2**(408-b)-rate(2**n,copies,0))//2**208
        C=room*U//(k*D)
        if C<=0: constraints.append((None,room))
        else:constraints.append((U//((C+1)*D)+1,room))
    g=max(t[0] if t[0]!=None else 2**40 for t in constraints)
    return y,constraints,g
def aggregate(z,name):
    y,cons,G=assess(z,name)
    d=z['challenge_domain'];g=z['grind']
    ok=G*d<=U
    print(name,'proof L,m',*y[:2],'g',g,G,'effective old/new',round(z['msg_trials'],1),
      round(U/((U//(G*d))*d),1) if ok else None,
      'max g',U//d,'constraints',[c[0] for c in cons],flush=True)
if __name__=='__main__':
    for r in json.load(open(root/'result/parameters.json'))['profiles']:
        z=r['certificate']
        if z['requests']!=33981680 or min(z['params']['pos'])!=z['params']['L']:continue
        if len(sys.argv)==1 or str(r['id']) in sys.argv:aggregate(z,str(r['id']))

