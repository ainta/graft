"""Matched local EIP-8141 fixtures, using its claim input, RLP and illustrative gas limits.
No network, chain state, account deployment or spending. All fixture seeds are public.
"""
from pathlib import Path
import json,sys,subprocess,copy,math
import rlp
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'reference'),str(ROOT)]
from gp5 import H,X,Reference,read_parameters
from upstream import sphincs
sphincs.keccak256=H
sphincs.shake256=X
PROFILE={q['id']:read_parameters(q) for f in ('parameters','wallet') for q in json.load(open(ROOT/f'result/{f}.json'))['profiles']}
DATA=ROOT/'result'/'frames'
DATA.mkdir(exist_ok=True,parents=True)
REV='b65a019600003b4dd7e8a4b39bc7961f7edecd95'
T=b'\x06'
SIGNER=b'\x13'*20
TO=b'\x16'*20
KEYZERO=bytes(32)
FEES=[10**17,10**9]
def proofAddress(j):return H(b'GRAFT local test verifier'+j.to_bytes(2,'big'))[-20:]
def template(j,nonce,pk,n,limit=105000,value=0,body=b''):
    # Three frames. A hypothetical signer contract would check the resolved claim,
    # approve execution and payment. The destination is an existing recipient.
    frames=[[3,0,proofAddress(j),[limit,0],0,H(pk)+KEYZERO+pk+bytes(n)],
            [1,3,b'',[12000,0],0,b''],[2,0,TO,[20000,0],value,body]]
    return [1,[],nonce,SIGNER,frames,FEES,[]]
def compute(tx):
    x=copy.deepcopy(tx)
    for f in x[4]:
        if f[0]==3:f[5]=[f[5][:64],len(f[5])-64]
    return H(T+rlp.encode(x))
def tokens(b):return 4*len(b)-3*b.count(0)
def costs(tx):
    enc=T+rlp.encode(tx)
    frames=tx[4]
    a,b,c=[len(rlp.encode(f)) for f in frames]
    content_bytes=a+b+c
    floor=12000+64*content_bytes
    intrinsic=12000+475*len(frames)
    for mode,flags,to,limits,value,x in frames:
        intrinsic+=4*(tokens(x[:64])+4*(len(x)-64) if mode==3 else tokens(x))
        if value>0 and to not in (b'',tx[3]):intrinsic+=6000
    standard=intrinsic+sum(f[3][0] for f in frames)
    state=sum(f[3][1] for f in frames)
    return dict(proof_frame_bytes=a,other_frame_bytes=b+c,content_bytes=content_bytes,wire_bytes=len(enc),
                floor=floor,intrinsic=intrinsic,standard_limit=standard,state_limit=state,
                max_gas=max(standard,floor)+state)
def fixture(j,n=16,ix=0,threads=10):
    # Use the same public test seed, indexed by ix, for matched runs.
    f=DATA/f'p{j}-k{ix}.raw'
    count=PROFILE[j].size if j>1 else sphincs.SIG
    with subprocess.Popen([str(ROOT/'work/fixture'),str(j),str(threads),str(ix)],
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as job:
        pk=bytes.fromhex(job.stdout.readline().strip())
        assert len(pk)==40
        if ix==0 and (ROOT/f'result/test-a/p{j}.pk').exists():
            assert pk==(ROOT/f'result/test-a/p{j}.pk').read_bytes()
        with f.with_suffix('.partial').open('wb') as stream:
            for i in range(n):
                tx=template(j,i,pk,count)
                m=compute(tx)+bytes(8)
                print(m.hex(),file=job.stdin,flush=True)
                sig=bytes.fromhex(job.stdout.readline().strip())
                assert len(sig)==count
                valid=Reference(PROFILE[j],pk).verify(m,sig) if j>1 else sphincs.verify(pk,m,sig)
                assert valid,(j,i)
                tx[4][0][5]=H(pk)+KEYZERO+pk+sig
                assert compute(tx)==m[:32]
                stream.write(pk+m+sig)
                if i==0 and ix==0:(DATA/f'p{j}.rlp').write_bytes(T+rlp.encode(tx))
        job.stdin.close()
        assert job.wait()==0
    f.with_suffix('.partial').replace(f)
    print('verified fixture',j,n,ix,costs(template(j,0,pk,count)),flush=True)
def records(j,ix=0):
    batch=(DATA/f'p{j}-k{ix}.raw').read_bytes()
    size=PROFILE[j].size if j>1 else sphincs.SIG
    n=size+80
    assert batch and len(batch)%n==0
    for i in range(len(batch)//n):
        b=batch[i*n:i*n+n]
        pk,msg,sig=b[:40],b[40:80],b[80:]
        tx=template(j,i,pk,len(sig))
        tx[4][0][5]=H(pk)+KEYZERO+pk+sig
        assert compute(tx)+bytes(8)==msg
        if ix==0 and i==0:assert (DATA/f'p{j}.rlp').read_bytes()==T+rlp.encode(tx)
        assert (Reference(PROFILE[j],pk).verify(msg,sig) if j>1 else sphincs.verify(pk,msg,sig))
        yield tx,pk,msg,sig
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with Python assertions enabled')
    for i in sys.argv[1:]:
        fixture(*map(int,i.split(',')))
