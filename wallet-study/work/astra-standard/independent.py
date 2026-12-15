"""Independent, scalar replay of the hierarchical signature and verifier.
Uses reference/gp5.py for the underlying graph and Python pycryptodome for Keccak.
This has no native code from the C++ verifier. Test seeds/messages only.
"""
from choices import choice,here,root,counts
import sys,hashlib,struct
sys.path.insert(0,str(root/'reference'))
from gp5 import Reference,GP5,H,X,be,I,parts,cut,pack,unpack

class TwinParams(GP5):
    @property
    def D(self):return 2**self.h*(self.O*(self.t*self.N)**self.r)**2
    @property
    def graph(self):return 1+2*super().graph

def params(id_):
    title,g,sections,s=choice(id_)
    q=sections[0][1]
    Pclass=TwinParams if g.get("k",1)==2 else GP5
    p=Pclass(id_,title,g['h'],0,g['L'],g['u'],g['r'],tuple(g['c']),(g['L'],)*(len(g['c'])-g['L']),
          g['e'],g['grind'],q['z'],q['base'],q['long'],q['T'])
    assert p.N==g['N'] and p.graph==g['work'] and p.D==g['D']
    if not g.get('counterless'):assert p.M==g['limit'] and p.A==q['limit']
    assert p.NW==q['N']
    return p,tuple(a for a,_ in sections),s

def sample(i):
    return bytes(range(36))+be(0x24252627^i)

class Ref(Reference):
    def __init__(self,id_,pk):
        p,self.heights,self.s=params(id_)
        self.detached=id_>=196
        self.direct=id_>=228
        self.slen=26 if id_>=204 else 24
        super().__init__(p,pk)
    def decode(self,d):
        if not isinstance(self.p,TwinParams):return super().decode(d)
        y=I(d);p=self.p
        if not self.direct and y>=p.M:raise ValueError('joint filter')
        y,i=divmod(y,1<<p.h)
        parts=[]
        for k in range(2):
            y,j=divmod(y,p.O)
            route=[j];words=[]
            for _ in range(p.r):
                y,j=divmod(y,p.t);route.append(j)
                y,j=divmod(y,p.N);words.append(self.table[j])
            parts.append((2*i+k,route,words))
        return i,parts
    def unrank(self,hash_):
        p=self.p;rank=I(hash_)%p.NW
        left=p.T;out=[]
        for j,w in enumerate(p.W):
            table=counts(tuple(p.W[j+1:]))
            for d in range(min(w,left)+1):
                n=table[left-d] if len(table)>left-d else 0
                if rank<n:break
                rank-=n
            else:raise ValueError('unranking counter')
            out.append(d);left-=d
        assert rank==left==0
        return out
    def recover_top(self,req,nodes):
        if not isinstance(self.p,TwinParams):return self.recover(req,nodes)
        i,branches=req
        size=self.p.r*self.p.m+self.p.u
        assert len(nodes)==2*size
        roots=[self.recover(r,nodes[k*size:(k+1)*size]) for k,r in enumerate(branches)]
        return self.label(self.A(15,i)+b''.join(roots))
    def sign_top(self,seed,req):
        if not isinstance(self.p,TwinParams):return self.graph(seed,req,req[0])
        i,branches=req
        a,x=self.graph(seed,branches[0],2*i)
        b,y=self.graph(seed,branches[1],2*i+1)
        return self.label(self.A(15,i)+a+b),x+y
    def ident(self,level,index):
        assert 0<=level<3 and 0<=index<2**28
        return level*2**28+index
    def verify_full(self,m,sig):
        if len(m)!=40 or len(sig)!=self.s['bytes']:return False
        try:
            start=self.slen+(0 if self.direct else 16)
            tag=sig[start:start+13] if self.detached else self.root
            y=X(self.A(3)+tag+m+sig[:self.slen],80) if self.direct else H(self.A(3)+tag+m+sig[:self.slen+4])
            req=self.decode(y)
            items=unpack(sig[start+13 if self.detached else start:],self.s['labels'])
            p=self.p; n=p.r*p.m+p.u
            if isinstance(p,TwinParams):n*=2
            x=self.recover_top(req,items[:n]); i=req[0]
            rest=items[n:]
            for level,h in enumerate(self.heights):
                j=self.ident(level,i)
                c=sig[self.slen+4+4*level:self.slen+8+4*level]
                digits=self.unrank(H(self.A(23,j)+x)) if self.direct else self.decode_w(H(self.A(23,j)+x+c))
                if digits is None:return False
                endpoints=b''.join(self.walk(self.A(21,j,0,k),v,w-d,w) for k,(w,d,v) in enumerate(zip(p.W,digits,rest)))
                x=self.label(self.A(22,j)+endpoints)
                x=self.climb(i,x,rest[p.z:p.z+h],3+level)
                rest=rest[p.z+h:];i>>=h
            if self.detached:x=self.label(self.A(25)+tag+x)
            return not rest and i==0 and x==self.root
        except (ValueError,OverflowError,IndexError): return False
    def tree(self,seed,level,i):
        h=self.heights[level];first=i>>h<<h
        leaves=[self.wots(seed,self.ident(level,j)) for j in range(first,first+2**h)]
        path=[]
        for k in range(1,h+1):
            path.append(leaves[(i-first)^1])
            leaves=[self.label(self.A(24,(first+j)//2,3+level,k)+leaves[j]+leaves[j+1]) for j in range(0,len(leaves),2)]
            i>>=1;first>>=1
        return leaves[0],path
    def from_seed_full(self,seed,msg):
        assert H(self.A(1)+seed)[:19]==self.P
        tag=H(self.A(1)+seed)[19:] if self.detached else self.root
        salt=X(self.A(2)+seed+msg,self.slen)
        if self.direct:y=X(self.A(3)+tag+msg+salt,80)
        else:
            for t in range(1<<32):
                y=H(self.A(3)+tag+msg+salt+be(t))
                if I(y)<self.p.M:break
            else:raise RuntimeError('route failure')
        req=self.decode(y)
        i=req[0]
        x,nodes=self.sign_top(seed,req)
        head=salt if self.direct else salt+be(t)
        for level,h in enumerate(self.heights):
            j=self.ident(level,i)
            if self.direct:digits=self.unrank(H(self.A(23,j)+x))
            else:
                for c in range(1<<32):
                    digits=self.decode_w(H(self.A(23,j)+x+be(c)))
                    if digits is not None:break
                else:raise RuntimeError('WOTS failure')
                head+=be(c)
            nodes.extend(self.wots(seed,j,digits))
            x,path=self.tree(seed,level,i);nodes.extend(path)
            i>>=h
        if self.detached:
            x=self.label(self.A(25)+tag+x);head+=tag
        assert x==self.root and i==0
        return head+pack(nodes)
def test(id_,vectors=None,offset=0,rebuild=True):
    p,heights,s=params(id_)
    data=(here/'build'/f'{id_}.raw' if vectors is None else vectors).read_bytes()
    n=80+s['bytes']
    assert len(data)%n==0 and len(data)>0
    pub=data[:40]; g=Ref(id_,pub)
    seed=bytes((i+offset)%256 for i in range(32))
    assert H(g.A(1)+seed)[:19]==g.P
    for i,v in enumerate(parts(data,n)):
        pk=v[:40]; msg=v[40:80]; sig=v[80:]
        assert pk==pub and msg==sample(i) and g.verify_full(msg,sig)
        if i==0:
            if rebuild:assert g.from_seed_full(seed,msg)==sig
            assert not g.verify_full(sample(1),sig)
            assert not g.verify_full(msg,sig[:-1])
            assert not g.verify_full(msg,sig+b'\0')
            for j in (0,23,24,27,28,31,32,35,36,39,40,52,53,116,631,3301,3799,4510,4741,len(sig)-1):
                bad=sig[:j]+bytes([sig[j]^1])+sig[j+1:]
                assert not g.verify_full(msg,bad)
            altered=bytes([pk[0]^1])+pk[1:]
            assert not Ref(id_,altered).verify_full(msg,sig)
            try:Ref(id_,pk[:39]+bytes([pk[-1]|1]))
            except ValueError:pass
            else:raise AssertionError('public key padding')
    print(id_,len(data)//n,'verified','resigned' if rebuild else 'verify-only',hashlib.sha256(data).hexdigest(),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    for item in [int(x) for x in sys.argv[1:] if x!='--verify-only'] or [181,182]:
        test(item,rebuild='--verify-only' not in sys.argv)
