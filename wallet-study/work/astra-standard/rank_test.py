"""Cross-check native fixed-width unranking and Python's arbitrary integers."""
from independent import Ref,here,counts
from choices import choice
from hashlib import sha256
from subprocess import run
rows=[];records=[]
for i in range(228,236):
    r=Ref(i,bytes(40));p=r.p;size=choice(i)[2][0][1]['table']
    N=p.NW;J=1<<256
    values=[0,1,2,N-1,N,N+1,2*N-1,2*N,2*N+1,J-1,(J//N)*N-1,(J//N)*N]
    for t in range(256):
        values.append(int.from_bytes(sha256(bytes([i,t])).digest(),'big'))
    for value in values:
        token=value.to_bytes(32,'big')
        dig=r.unrank(token)
        assert all(k<=c for k,c in zip(dig,p.W)) and sum(dig)==p.T
        rank=0;remaining=p.T
        for j,k in enumerate(dig):
            suffix=counts(tuple(p.W[j+1:]))
            rank+=sum(suffix[remaining-d] for d in range(k) if remaining-d<len(suffix))
            remaining-=k
        assert rank==value%N and remaining==0
        rows.append(f'{i} {token.hex()}');records.append(f'{i} {bytes(dig).hex()} {size}')
    print(i,'cases',len(values),'bytes',size,flush=True)
data=run([str(here/'build/rank_test')],input='\n'.join(rows)+'\n',text=True,capture_output=True,check=True)
assert data.stdout.splitlines()==records
print('cross_checked',len(rows),flush=True)
