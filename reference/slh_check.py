"""Independent SHAKE-128 verifier. Python standard library only."""
from hashlib import shake_256
from pathlib import Path
from math import ceil
from struct import pack
from dataclasses import dataclass
from functools import partial

def split(z,n):
    assert len(z)%n==0
    return [z[i:i+n] for i in range(0,len(z),n)]

def digest(x,n=16):
    return shake_256(x).digest(n)

def base(z,b,k):
    v=int.from_bytes(z,'big')
    return [(v>>(8*len(z)-i*b))%(1<<b) for i in range(1,k+1)]

def recover(pk,msg,sig,ctx=b'',*,draft=True,fast=False):
    P,target=split(pk,16)
    if draft:hp,d,a,k,b=(22,1,24,6,2)
    elif fast:hp,d,a,k,b=(3,22,6,33,4)
    else:hp,d,a,k,b=(9,7,12,14,4)
    count=128//b
    w=1<<b
    check=((count*(w-1)).bit_length()+b-1)//b
    assert len(sig)==16*(1+k*(a+1)+d*(hp+count+check))
    sig=iter(split(sig,16))
    x,t,j=ceil(k*a/8),ceil((d-1)*hp/8),ceil(hp/8)
    msg0=bytes([0,len(ctx)])+ctx+msg
    dig=digest(next(sig)+pk+msg0,x+t+j)
    ids=base(dig[:x],a,k)
    tree=int.from_bytes(dig[x:x+t],'big')%(1<<((d-1)*hp))
    leaf=int.from_bytes(dig[x+t:],'big')%(1<<hp)
    layer=0
    def call(typ,data,kp=0,u=0,v=0):
        adr=layer.to_bytes(4,'big')+tree.to_bytes(12,'big')+pack('>IIII',typ,kp,u,v)
        return digest(P+adr+data)
    def ascend(typ,kp,v,idx,steps):
        for z in range(1,steps+1):
            sibling=next(sig)
            v=call(typ,(sibling+v if idx&1 else v+sibling),kp,z,idx//2)
            idx//=2
        return v
    roots=[]
    for i,k0 in enumerate(ids):
        loc=(i<<a)+k0
        roots.append(ascend(3,leaf,call(3,next(sig),leaf,0,loc),loc,a))
    v=call(4,b''.join(roots),leaf)
    for layer in range(d):
        digits=base(v,b,count)
        cs=sum(w-1-x for x in digits)
        digits.extend((cs>>(i*b))%w for i in reversed(range(check)))
        ends=[]
        for i,p in enumerate(digits):
            y=next(sig)
            for step in range(p,w-1):y=call(0,y,leaf,i,step)
            ends.append(y)
        v=ascend(2,0,call(1,b''.join(ends),leaf),leaf,hp)
        leaf=tree%(1<<hp)
        tree>>=hp
    assert next(sig,None) is None
    return v==target

def main():
    import sys
    path=Path(__file__).resolve().parents[1]/'data'/'v2'
    acvp=[bytes.fromhex(s) for s in (path/'acvp.txt').read_text().splitlines()]
    assert recover(acvp[1][-32:],acvp[2],acvp[4],acvp[3],draft=False)
    pre=Path(sys.argv[1]) if len(sys.argv)>1 else path/'ipd'
    pk=pre.with_suffix('.pk').read_bytes()
    sig=pre.with_suffix('.sig').read_bytes()
    msg=bytes(range(36))
    assert recover(pk,msg,sig)
    assert not recover(pk,msg+b'\0',sig)
    for off in (0,16,256,2415,2416,3503,3504,len(sig)-1):
        z=bytearray(sig);z[off]^=1
        assert not recover(pk,msg,bytes(z))
    print("independent hashlib SHAKE verifier matched FIPS 205 ACVP tc219 and the draft vector")
if __name__=='__main__':main()
