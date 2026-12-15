"""Single-source constants for the GP5 Rust witness and the zkDSL constraints."""
from pathlib import Path
import sys,json
HEREVM=Path(__file__).resolve().parent
sys.path.insert(0,str(HEREVM.parent/'reference'))
from gp5 import read_parameters, words
def read_profiles():
    data=json.loads((HEREVM.parent/'result/parameters.json').read_text())
    wallet=json.loads((HEREVM.parent/'result/wallet.json').read_text())
    return [read_parameters(q) for q in data["profiles"]+wallet['profiles'] if q["id"]>=61]
profiles=read_profiles()
up=HEREVM.parent/'work/leanVM'
pilot=HEREVM.parent/'work/pilot'
dst=pilot/'crates/aggregation/src'
class Plan:
 def __init__(self,p,w=False):
    self.groups=[]
    self.starts=[]
    self.digits=[]
    def field(name,n,split=True):
        self.starts.append(len(self.digits))
        parts=((n-1).bit_length()+3)//4 if split else 0
        self.groups.append((n,parts))
        for j in range(max(parts,1)):
            radix=n if not parts else min(16,((n-1)>>(4*j))+1)
            self.digits.append((name,j,radix,self.r<<(4*j)))
        self.r*=n
    self.r=1
    if not w:
        field("index",1<<p.h)
        field("first",1<<p.u)
        for j in range(p.r):
            field('s'+str(j),1<<p.L)
            field('r'+str(j),p.N)
        assert self.r==p.D
        bound=p.M//p.D
    else:
        for j,c in enumerate(p.W):field('d'+str(j),c+1,False)
        assert self.r==p.DW
        bound=p.A//p.DW
    assert bound>=1
    self.limit=[]
    for j in range(((bound-1).bit_length()+3)//4):
        self.limit.append(((bound-1)>>(4*j))&15)
        self.digits.append(('q',j,16,self.r<<(4*j)))
    self.columns=[[(r>>(16*k))&65535 for k in range(16)] for _,_,_,r in self.digits]
    assert all(c[3]<(1<<256) for c in self.digits)
    assert sum(c[2]-1 for c in self.digits)<65536
    self.length=len(self.digits)+len(self.limit)*2+16
 def code(self):
    return 'Encoding {groups:&%s,limit:&%s,columns:&%s}'%(self.groups,self.limit,self.columns)
def config(p):
 table=[x for word in words(p.c,p.e) for x in word]
 return f'Config {{id:{p.id},size:{p.size},a:{p.a},b:{p.b},u:{p.u},l:{p.L},r:{p.r},caps:&{list(p.c)},pos:&{list(p.pos)},z:{p.z},words:&{table},msg:{Plan(p).code()},wots:{Plan(p,True).code()}}}'
def output():
 print([(q.id,q.size, q.N, q.m, q.M//q.D,q.A//q.DW) for q in profiles])
 (dst/'graft_config.rs').write_text('static CONFIGS: &[Config] = &[\n'+',\n'.join(config(p) for p in profiles)+'\n];\n')
if __name__=='__main__':output()

