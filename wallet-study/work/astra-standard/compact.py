"""Key-specific public acceleration data can be cut to the leaf rows.
A helper holding these rows fetches just one block, computes public paths,
then sends one small proof. A separate party rechecks the assembled bytes.
No signing secret is used here. Public fixtures come from demo.sh.
"""
from helper import route,read_path,assemble
from independent import Ref,pack,unpack,cut,here
from cacheplans import metrics
from sys import argv

def shrink(ref,top,block):
    d,b,a=ref.heights
    def leaves(data,n):
        return pack([data[i:i+21] for i in range(0,21*n,21)])
    top2=leaves(top,1<<a)
    block2=leaves(block,1<<b)+block[21*((2<<b)-2):]
    return top2,block2

def path(ref,blob,layer,target):
    height=ref.heights[layer];n=1<<height
    items=unpack(blob,n)
    offset=target//n*n
    hashes=0;siblings=[]
    while len(items)>1:
        siblings.append(items[(target-offset)^1])
        if len(items)==2:break
        offset//=2;target//=2
        hashes+=len(items)//2
        items=[ref.label(ref.A(24,offset+k//2,3+layer,len(siblings))+items[k]+items[k+1])
               for k in range(0,len(items),2)]
    assert len(siblings)==height and hashes==n-2
    return siblings,hashes

def make_proof(id_,pk,msg,reply,tiny_top,tiny_block):
    ref,idx,group=route(id_,pk,msg,reply)
    return by_index(id_,pk,idx>>ref.heights[0],tiny_top,tiny_block)

def by_index(id_,pk,middle_index,tiny_top,tiny_block):
    # A remote source, if used, only needs the public profile, account and
    # middle index. It need not receive the new message or signature fragment.
    ref=Ref(id_,pk)
    d,b,a=ref.heights
    if not 0<=middle_index<(1<<(b+a)):raise ValueError('bad index')
    group=middle_index>>b
    ct=0 if ref.direct else 4
    size=162*(1<<b)//8
    # All heights considered have at least four leaves, so there is no
    # terminal padding byte shared between the leaf row and the ticket.
    if len(tiny_block)!=size+ct+(162*ref.p.z+7)//8:raise ValueError('wrong size')
    mpath,mwork=path(ref,tiny_block[:size],1,middle_index)
    w=unpack(tiny_block[size+ct:],ref.p.z)
    tpath,twork=path(ref,tiny_top,2,group)
    return tiny_block[size:size+ct]+pack(mpath+w+tpath),mwork+twork

def join_proof(id_,pk,msg,reply,proof):
    ref,idx,group=route(id_,pk,msg,reply)
    ct=0 if ref.direct else 4
    offset=13+ref.slen+3*ct
    left=unpack(reply[offset:],ref.s['signer_labels'])
    right=unpack(proof[ct:],ref.s['helper_labels'])
    sig=reply[13:offset]+proof[:ct]+reply[:13]+pack(left+right)
    if not ref.verify_full(msg,sig):raise ValueError('invalid response or public proof')
    return sig

def check(i):
    rec=metrics(i);base=here/'build'/f'demo-{i}'
    pk,msg,reply,top,block=[base.with_suffix('.'+ext).read_bytes() for ext in ('pk','msg','part','top','block')]
    ref,idx,group=route(i,pk,msg,reply)
    a,b=shrink(ref,top,block)
    proof,work=make_proof(i,pk,msg,reply,a,b)
    assert len(a)+len(b)*rec['branches']==rec['leaf_bytes'] and work==rec['leaf_extra']
    assert len(proof)==rec['helper_proof'] and len(reply)==rec['device_packet']
    result=join_proof(i,pk,msg,reply,proof)
    assert result==assemble(i,pk,msg,reply,top,block)==base.with_suffix('.sig').read_bytes()
    for ext,data in [('leaves',a),('shard',b),('proof',proof)]:
        base.with_suffix('.'+ext).write_bytes(data)
    def flip(data,n):
        out=bytearray(data);out[n]^=0x80;return bytes(out)
    for bad in [flip(proof,0),flip(proof,len(proof)//2),flip(proof,len(proof)-1),proof[:-1],proof+b'0']:
        try:join_proof(i,pk,msg,reply,bad)
        except ValueError:pass
        else:raise AssertionError('changed proof')
    # Change a byte of the selected sibling at the leaf row.
    d,h,_=ref.heights
    for t,u in [(flip(a,(group^1)*162//8+1),b),(a,flip(b,(((idx>>d)%(1<<h))^1)*162//8+1))]:
        try:
            other,_=make_proof(i,pk,msg,reply,t,u)
            join_proof(i,pk,msg,reply,other)
        except ValueError:pass
        else:raise AssertionError('changed public path')
    print(i,'leaf_rows',len(a),len(b),'all',rec['leaf_bytes'],'proof',len(proof),'work',work,
          'same_bytes',len(result),'negative',7,flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    for i in list(map(int,argv[1:])) or [204,212,220,221,222,223,224,225,226,227]:check(i)
