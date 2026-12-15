"""Independent scalar GP5 signer with supplied upper authentication path and verifier."""
from dataclasses import replace
from functools import cached_property
from hashlib import shake_256
from itertools import chain
import struct
from Crypto.Hash import keccak
from params import J,words
from params import Profile as GP5

def H(x):return keccak.new(digest_bits=256,data=x).digest()
def X(x,k):return shake_256(x).digest(k)
def cut(x):return x[:-1]+bytes([x[-1]&192])

def join(xs):return b''.join(xs)
def I(x):return int.from_bytes(x,'big')
def be(i,n=4):return i.to_bytes(n,'big')
def parts(x,n):return [x[i:i+n] for i in range(0,len(x),n)]

def pack(nodes):
    N=len(nodes[0]);BITS=8*N-6
    a=0
    for node in nodes:
        assert len(node)==N and node==cut(node)
        a=(a<<BITS)|(I(node)>>6)
    size=len(nodes)*BITS
    return be(a<<(-size%8),(size+7)//8)

def unpack(blob,count,BITS=162):
    if len(blob)!=(count*BITS+7)//8:raise ValueError('packed length')
    skip=(-count*BITS)%8
    a=I(blob)
    if a%(1<<skip):raise ValueError('padding')
    a>>=skip
    nodes=[]
    for _ in range(count):
        a,z=divmod(a,1<<BITS)
        nodes.append(be(z<<6,(BITS+7)//8))
    return nodes[::-1]

class Reference:
    def __init__(self,p,pk):
        if len(pk)!=19+p.n or pk[-1]&63:raise ValueError('public key')
        self.p=p
        self.pk=pk
        self.P,self.root=pk[:19],pk[19:]
        self.params=bytes([0x85,p.id])

    def label(self,x):return cut(H(x)[:self.p.n])

    @cached_property
    def table(self):return tuple(words(self.p.c,self.p.e))

    def A(self,role,i=0,x=0,y=0,z=0,w=0,v=0):
        P=bytes(19) if role in (1,4) else self.P
        return self.params+P+struct.pack('>BIBBHBB',role,i,x,y,z,w,v)

    def prehash(self,M,ctx):
        if len(M)!=40 or ctx:raise ValueError("GP5 requires a 40-byte message")
        return M

    def walk(self,a,x,start,end):
        for j in range(start,end):x=self.label(a[:-1]+bytes([j])+x)
        return x

    def decode(self,d):
        p=self.p
        q=I(d)
        if q>=p.M:raise ValueError('filter')
        q,i=divmod(q,1<<p.h)
        q,owner=divmod(q,p.O)
        owners=[owner]
        codes=[]
        for _ in range(p.r):
            q,slot=divmod(q,p.t)
            q,z=divmod(q,p.N)
            owners.append(slot)
            codes.append(self.table[z])
        return i,owners,codes

    def decode_w(self,d):
        y=I(d)
        if y>=self.p.A:return None
        v=[]
        for c in self.p.W:
            y,z=divmod(y,c+1)
            v.append(z)
        return v if sum(v)==self.p.T else None

    def climb(self,i,child,path,kind):
        for k,other in enumerate(path,1):
            addr=self.A(24,i//2,kind,k)
            child=self.label(addr+(other+child if i%2 else child+other))
            i//=2
        return child

    def recover(self,req,pos):
        p=self.p
        index,owners,codes=req
        child=b''
        for layer in reversed(range(p.r)):
            owner=owners[layer]
            word=codes[layer]
            route=p.t+owners[layer+1]
            y=pos[layer*p.m:(layer+1)*p.m]
            def a(role,heap,digit=0):return self.A(role,index,layer,owner,heap,digit)
            def guard(d):
                return join(self.walk(a(11,route,k),y[k],p.c[k]-word[k],p.c[k])
                           for k,dep in enumerate(p.pos,p.L) if dep==d)
            child=self.label(a(13,route)+guard(p.L)+child)
            for d in reversed(range(p.L)):
                left=self.walk(a(12,route),child,0,p.c[d])
                right=self.walk(a(12,route^1),y[d],p.c[d]-word[d],p.c[d])
                if route%2:left,right=right,left
                route//=2
                child=self.label(a(13,route)+guard(d)+left+right)
        k=p.O+owners[0]
        for z in pos[p.r*p.m:]:
            child=self.label(self.A(14,index,0,0,k//2)+(z+child if k%2 else child+z))
            k//=2
        return child

    def verify(self,M,sig,ctx=b''):
        p=self.p
        if len(sig)!=p.size:return False
        try:
            m=self.prehash(M,ctx)
            req=self.decode(H(self.A(3)+self.root+m+sig[:28]))
            nodes=unpack(sig[32:],p.labels,p.bits)
        except ValueError:return False
        k=p.r*p.m+p.u
        child=self.recover(req,nodes[:k])
        child=self.climb(req[0],child,nodes[k:k+p.b],1)
        i=req[0]>>p.b
        w=self.decode_w(H(self.A(23,i)+child+sig[28:32]))
        if w is None:return False
        ends=join(self.walk(self.A(21,i,0,j),x,c-v,c) for j,(x,c,v)
                  in enumerate(zip(nodes[k+p.b:],p.W,w)))
        return self.climb(i,self.label(self.A(22,i)+ends),nodes[-p.a:],0)==self.root

    @classmethod
    def from_seed(cls,p,seed):
        if len(seed)!=32:raise ValueError('seed')
        obj=cls(p,bytes(19+p.n))
        P=H(obj.A(1)+seed)[:19]
        return cls(p,P+bytes(p.n))

    def wots(self,seed,i,v=None):
        nodes=[cut(x) for x in parts(X(self.A(20,i)+seed,self.p.n*self.p.z),self.p.n)]
        ends=[self.walk(self.A(21,i,0,j),x,0,c-(v[j] if v is not None else 0))
                      for j,(c,x) in enumerate(zip(self.p.W,nodes))]
        return ends if v is not None else self.label(self.A(22,i)+join(ends))

    @classmethod
    def keygen(cls,p,seed):
        obj=cls.from_seed(p,seed)
        nodes=[obj.wots(seed,i) for i in range(1<<p.a)]
        cache={}
        for j in range(p.a):
            if j in p.levels:cache[j]=nodes
            nodes=[obj.label(obj.A(24,i//2,0,j+1)+nodes[i]+nodes[i+1]) for i in range(0,len(nodes),2)]
        return cls(p,obj.P+nodes[0]),cache

    def path(self,seed,cache,i):
        def node(k,j):
            if k in cache:return cache[k][j]
            if k==0:return self.wots(seed,j)
            return self.label(self.A(24,j,0,k)+node(k-1,2*j)+node(k-1,2*j+1))
        return [node(k,(i>>k)^1) for k in range(self.p.a)]


    def graph(self,seed,req,index):
        p=self.p
        selected,owners,codes=req
        cursor=iter(parts(X(self.A(10,index)+seed,p.n*p.guards),p.n))
        route=[[None]*p.m for _ in range(p.r)]
        succ=[b'']*p.t
        for layer in reversed(range(p.r)):
            roots=[]
            for owner in range(p.t if layer else p.O):
                # First materialize starts in specification order. Evaluate
                # the tree recursively in a different order from the C++ code.
                raw={}
                for z in reversed(range(1,p.t*2)):
                    for digit,d in enumerate(p.pos,p.L):
                        if d==z.bit_length()-1:raw[z,digit]=cut(next(cursor))
                want=index==selected and owner==owners[layer]
                path=p.t+owners[layer+1]
                def chain0(a,x,digit,capture):
                    stop=p.c[digit]
                    if want and capture:
                        r=stop-codes[layer][digit]
                        route[layer][digit]=self.walk(a,x,0,r)
                    return self.walk(a,x,0,stop)
                def node(z,d):
                    gx=join(chain0(self.A(11,index,layer,owner,z,j),raw[z,j],j,
                                    z==(path>>(p.L-d))) for j,pos in enumerate(p.pos,p.L) if d==pos)
                    cons=succ[z-p.t] if d==p.L else node(2*z,d+1)+node(2*z+1,d+1)
                    v=self.label(self.A(13,index,layer,owner,z)+gx+cons)
                    if d:
                        return chain0(self.A(12,index,layer,owner,z),v,d-1,z==(path>>(p.L-d))^1)
                    return v
                roots.append(node(1,0))
            succ=roots
        assert next(cursor,None) is None
        trail=[]
        loc=owners[0]
        while len(succ)>1:
            trail.append(succ[loc^1])
            loc//=2
            succ=[self.label(self.A(14,index,0,0,(len(succ)+i)//2)+succ[i]+succ[i+1])
                  for i in range(0,len(succ),2)]
        return succ[0],list(chain.from_iterable(route))+trail

    def sign(self,seed,M,ctx=b'',*,cache=None,public_path=None):
        p=self.p
        assert self.P==Reference.from_seed(p,seed).P
        digest=self.prehash(M,ctx)
        salt=X(self.A(2)+seed+digest,24)
        for trial in range(J):
            v=H(self.A(3)+self.root+digest+salt+be(trial))
            if I(v)<p.M:break
        else:return None
        req=self.decode(v)
        i=req[0]>>p.b
        roots=[]
        for j in range(i<<p.b,(i+1)<<p.b):
            x,rc=self.graph(seed,req,j)
            roots.append(x)
            if j==req[0]:nodes=rc
        for z in range(1,p.b+1):
            nodes.append(roots[((req[0]-(i<<p.b))>>(z-1))^1])
            roots=[self.label(self.A(24,(i<<(p.b-z))+j//2,1,z)+roots[j]+roots[j+1]) for j in range(0,len(roots),2)]
        for wtrial in range(J):
            w=self.decode_w(H(self.A(23,i)+roots[0]+be(wtrial)))
            if w is not None:break
        else:return None
        nodes.extend(self.wots(seed,i,w))
        # The public-path option allows a cross-implementation test without
        # rebuilding a multi-billion-hash top tree in Python.
        if public_path is None:public_path=self.path(seed,cache,i)
        assert len(public_path)==p.a
        nodes.extend(public_path)
        sig=salt+be(trial)+be(wtrial)+pack(nodes)
        assert self.verify(M,sig,ctx)
        return sig


def read_parameters(item):
    c=item['certificate']
    kw=dict(c['params'])
    if kw.pop('bits')!=162:raise ValueError('GP5 label size')
    kw['b']=c['tree_bottom']
    del kw['h']
    p=GP5(item['id'],item['name'],g=c['grind'],**{k:tuple(v) if isinstance(v,list) else v for k,v in kw.items()})
    assert (p.size,p.verify,p.cache,p.keygen,p.static)==tuple(c['speeds'][k] for k in ('bytes','verify','cache','keygen','static'))
    assert p.M==int(c['message_limit'],16) and p.A==int(c['wots_limit'],16)
    return p
