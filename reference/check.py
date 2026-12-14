"""Check all public example signatures with Python and PyCryptodome."""
from reference import *
from sets import profiles,Long,Eth
from reference_long import LongReference
from pathlib import Path
import json
class Ethereum(Reference):
    def __init__(self,p,pk):
        super().__init__(p,pk)
        self.params=b"GP\x03"+bytes([p.id])
    def verify(self,M,sig,ctx=b''):
        p=self.p
        if len(sig)!=p.size:return False
        try:
            if len(M)!=36 or ctx:return False
            m=M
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


def run():
    for p in profiles:
        v=json.loads((Path(__file__).parent/'vectors'/f'g{p.id}.json').read_text())
        pk,M,s=[bytes.fromhex(v[k]) for k in ('public_key','message','signature')]
        c=LongReference if isinstance(p,Long) else Ethereum if isinstance(p,Eth) else Reference
        verifier=c(p,pk)
        assert p.size==len(s) and verifier.verify(M,s)
        assert not verifier.verify(bytes([1])+M[1:],s)
        assert not verifier.verify(M,s[:-1])
        for j in [0,24,28,32,len(s)//2,len(s)-10]:
            test=bytearray(s);test[j]^=128
            assert not verifier.verify(M,bytes(test))
        print(v['parameter'],len(pk),len(s),'OK')
if __name__=='__main__':run()
