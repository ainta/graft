"""Public-only assembler for a detached wallet response and two cache files.

The API accepts the public key, message, device reply, upper row data and one
selected block. None is used as an input for another signature by the device.
The verifier runs before returning a candidate. A damaged cache is recoverable.
"""
from independent import Ref,H,X,pack,unpack,cut,here
import sys
def route(id_,pk,msg,reply):
    if id_<196 or len(msg)!=40:raise ValueError('not a detached response')
    ref=Ref(id_,pk)
    # reply = marker(13), salt(24 or 26), route and two WOTS counters, packed body
    if len(reply)!=(13 if ref.direct else 25)+ref.slen+(162*ref.s['signer_labels']+7)//8:raise ValueError('response length')
    y=X(ref.A(3)+reply[:13]+msg+reply[13:13+ref.slen],80) if ref.direct else H(ref.A(3)+reply[:13]+msg+reply[13:17+ref.slen])
    i=ref.decode(y)[0]
    d,b,a=ref.heights
    return ref,i,i>>(d+b)
def read_path(rows,h,i):
    if len(rows)!=21*((2<<h)-2):raise ValueError('row length')
    n=1<<h;start=0
    path=[]
    while n>1:
        pos=start+21*((i%n)^1)
        x=rows[pos:pos+21]
        if cut(x)!=x:raise ValueError('label padding')
        path.append(x)
        start+=21*n;i>>=1;n>>=1
    return path
def assemble(id_,pk,msg,reply,top,block):
    ref,i,group=route(id_,pk,msg,reply)
    d,b,a=ref.heights;s=ref.s
    if len(block)!=s['shard'] or len(top)!=s['upper']:raise ValueError('cache length')
    h=(13 if ref.direct else 25)+ref.slen
    ctr=0 if ref.direct else 4
    nodes=unpack(reply[h:],s['signer_labels'])
    k=21*((2<<b)-2)
    nodes+=read_path(block[:k],b,i>>d)
    nodes+=unpack(block[k+ctr:],ref.p.z)
    nodes+=read_path(top,a,group)
    head=reply[13:h]+block[k:k+ctr]+reply[:13]
    sig=head+pack(nodes)
    if not ref.verify_full(msg,sig):raise ValueError('invalid assembled signature')
    return sig
def fixture(i,vector=None):
    base=here/'build'/f'demo-{i}'
    pk,msg,reply,top,block=[base.with_suffix('.'+suffix).read_bytes() for suffix in ('pk','msg','part','top','block')]
    ref,idx,g=route(i,pk,msg,reply)
    sig=assemble(i,pk,msg,reply,top,block)
    base.with_suffix('.sig').write_bytes(sig)
    # The following is only a test against an existing byte sequence, never
    # used by the actual public-only assembler.
    with (vector or (here/f'build/{i}.raw')).open('rb') as f:
        assert f.read(80+len(sig))==pk+msg+sig
    def flip(buf,pos):
        alt=bytearray(buf);alt[pos]^=64;return bytes(alt)
    args=[pk,msg,reply,top,block]
    d,b,a=ref.heights
    tests=[(0,5),(1,9),(2,0),(2,26),(2,len(reply)-2),
           (3,21*(g^1)),(4,21*(((idx>>d)%(1<<b))^1)),(4,len(block)-5)]
    for k,pos in tests:
        bad=args[:];bad[k]=flip(bad[k],pos)
        try: assemble(i,*bad)
        except ValueError: pass
        else:raise AssertionError((i,k,pos))
    for k in range(5):
        bad=args[:];bad[k]=bad[k][:-1]
        try: assemble(i,*bad)
        except ValueError:pass
        else:raise AssertionError((i,k,'short'))
    print(i,'index',idx,'group',g,'device_bytes',len(reply),'full_bytes',len(sig),'negative_tests',len(tests)+5)
if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    for i in list(map(int,sys.argv[1:])) or [196,197,198,202]:fixture(i)
