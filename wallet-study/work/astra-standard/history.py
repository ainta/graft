"""Reuse upper authentication data from an earlier *public* signature.
An earlier signature for the adjacent middle leaf provides its own leaf
through verification and the other via the first Merkle sibling. No cache
provisioner, message from the new request, or seed is passed to extract().
"""
from compact import join_proof
from helper import route
from independent import Ref,pack,unpack,here
from cacheplans import metrics
import sys,math
class Recorder(Ref):
    def climb(self,i,child,path,kind):
        if kind==4:
            self.middle_index=i
            self.middle_leaf=child
            self.sibling_leaf=path[0]
        return super().climb(i,child,path,kind)

def extract(id_,pk,old_msg,old_sig,new_middle_index):
    r=Recorder(id_,pk)
    if not r.verify_full(old_msg,old_sig):raise ValueError("archive entry failed verification")
    if (r.middle_index>>1)!=(new_middle_index>>1):raise LookupError("no proof for this leaf pair")
    start=r.slen+(0 if r.direct else 16)
    ct=b'' if r.direct else old_sig[start-4:start]
    nodes=unpack(old_sig[start+13:],r.s['labels'])
    suffix=nodes[r.s['signer_labels']:]
    assert suffix[0]==r.sibling_leaf and len(suffix)==r.s['helper_labels']
    if r.middle_index!=new_middle_index:suffix[0]=r.middle_leaf
    return ct+pack(suffix)

def hit_rate(i,n):
    rec=metrics(i);pairs=rec['branches']*rec['middle_leaves']//2
    return -math.expm1(n*math.log1p(-1./pairs))

def check(id_):
    stem=here/'build'/f'history-{id_}'
    pk=stem.with_suffix('.pk').read_bytes()
    def fixture(x):
        return tuple((here/'build'/f'history-{id_}-{x}.{ext}').read_bytes() for ext in ('msg','sig','reply'))
    rows=[fixture(j) for j in (0,1)]
    for j in (0,1):
        oldm,olds,_=rows[j]
        for k in (0,1):
            m,sig,reply=rows[k]
            ref,idx,group=route(id_,pk,m,reply)
            mid=idx>>ref.heights[0]
            proof=extract(id_,pk,oldm,olds,mid)
            assert len(proof)==metrics(id_)['helper_proof']
            assert join_proof(id_,pk,m,reply,proof)==sig
            try:extract(id_,pk,oldm,olds,mid^2)
            except LookupError:pass
            else:raise AssertionError("unexpected pair")
            try:extract(id_,pk,oldm,olds[:-1],mid)
            except ValueError:pass
            else:raise AssertionError("short old signature")
    print(id_,'same or adjacent',4,'negative',8,'proof_bytes',len(proof),
          'expected_hits',*[round(hit_rate(id_,n),8) for n in (1000,130687,1000000)])
if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    for i in list(map(int,sys.argv[1:])) or [225,230]:check(i)
