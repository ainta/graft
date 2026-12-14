"""Independently check the exported C++ fixtures and the three SHAKE comparators."""
from pathlib import Path
from slh_check import recover
from sets import profiles,Long
general=[p for p in profiles if isinstance(p,Long)]
from reference_long import LongReference
from collections import Counter
import sys
base=Path(sys.argv[1])/"round1"
def check(p):
    pref=base/f'p{p.id}'
    m=36
    k=p.n+21
    width=p.size+m+k
    raw=pref.with_suffix('.raw').read_bytes()
    records=[raw[i:i+width] for i in range(0,len(raw),width)]
    log=pref.with_suffix('.log').read_text().splitlines()
    assert len(raw)==40*width and len(log)==41
    assert records[0]==pref.with_suffix('.pk').read_bytes()+bytes(range(m))+pref.with_suffix('.sig').read_bytes()
    assert int(log[0].split()[3])==p.keygen and int(log[0].split()[5])==p.cache
    assert len({r[k:k+m] for r in records})==40
    vr=LongReference(p,records[0][:k])
    for j,(r,row) in enumerate(zip(records,log[1:])):
        msg=r[k:k+m];sig=r[k+m:]
        assert r[:k]==vr.pk and len(msg)==m and len(sig)==p.size
        assert vr.verify(msg,sig)
        assert int(row.split()[7])==p.verify and int(row.split()[9])==len(sig)
        if j==0:
            assert not vr.verify(msg+b'0',sig)
            assert not vr.verify(msg,sig[:-1])
            for spot in (0,24,28,p.head,p.head+10,len(sig)//2,len(sig)-17,len(sig)-1):
                t=bytearray(sig);t[spot]^=0x80
                assert not vr.verify(msg,bytes(t))
    print('id',p.id,'length',p.size,'baseline',len(records),'verify perms',p.verify,'checked',flush=True)
def compare():
    for name in ['128s','128f']:
        path=base/name
        pk=path.with_suffix('.pk').read_bytes()
        sig=path.with_suffix('.sig').read_bytes()
        M=bytes(range(36))
        rec=lambda msg:recover(pk,msg,sig,draft=name=='ipd',fast=name=='128f')
        assert rec(M) and not rec(M+b'0')
        print(name,len(sig),'Python hashlib SHAKE pass',flush=True)
if __name__=='__main__':
    compare()
    for p in general:check(p)

