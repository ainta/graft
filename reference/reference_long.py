"""Independent GP4 verifier over the public bytes."""
import struct
from reference import Reference,unpack,H,join,I
class LongReference(Reference):
    def __init__(self,p,pk):
        if len(pk)!=21+p.n or pk[-1]&63:raise ValueError('public key')
        self.p=p; self.pk=pk
        self.P,self.root=pk[:21],pk[21:]
        self.params=b'GP\x04'+bytes([p.id])
    def A(self,role,i=0,x=0,y=0,z=0,w=0,v=0):
        P=bytes(21) if role==1 else self.P
        return self.params+P+struct.pack('>BQBBHBB',role,i,x,y,z,w,v)
    def walk(self,a,x,start,end):
        if a[25]!=21:return super().walk(a,x,start,end)
        for j in range(start,end):x=self.label(a[:-2]+j.to_bytes(2,'big')+x)
        return x
    def verify(self,M,sig,ctx=b''):
        p=self.p
        if len(M)!=36 or ctx or len(sig)!=p.size:return False
        try:
            req=self.decode(H(self.A(3)+self.root+M+sig[:28]))
            nodes=unpack(sig[p.head:],p.labels,p.bits)
        except ValueError:return False
        k=p.r*p.m+p.u
        child=self.recover(req,nodes[:k])
        child=self.climb(req[0],child,nodes[k:k+p.b],1)
        i=req[0]>>p.b; k+=p.b
        for tier,height in enumerate(p.layer_sizes):
            t=p.tiers[tier]
            cw=sig[28+4*tier:32+4*tier]
            y=I(H(self.A(23,i,tier)+child+cw))
            if y>=t.A:return False
            w=[]
            for cap in t.W:
                y,z=divmod(y,cap+1)
                w.append(z)
            if sum(w)!=t.T:return False
            ends=join(self.walk(self.A(21,i,tier,j),x,c-v,c) for j,(x,c,v)
                      in enumerate(zip(nodes[k:k+t.z],t.W,w)))
            k+=t.z
            child=self.climb(i,self.label(self.A(22,i,tier)+ends),nodes[k:k+height],tier+2)
            k+=height
            i>>=height
        return child==self.root and k==len(nodes) and i==0

