#!/usr/bin/env python3
"""Cross-check every timed signature and all 64 batch inputs against Python."""
from pathlib import Path
import csv, json, sys, hashlib
from Crypto.Hash import keccak
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'check'))
import gp5,sphincs
SIZES={1:6772,72:3799,77:3819}
PROFILES={p['id']:gp5.read_parameters(p) for p in json.loads((ROOT/'check/wallet.json').read_text())['profiles'] if p['id'] in SIZES}
def check(ok,what):
    if not ok:raise ValueError(what)
def verify(profile,raw):
    pk,m,sig=raw[:40],raw[40:80],raw[80:]
    check(len(sig)==SIZES[profile],'signature size')
    if profile==1:valid=sphincs.verify(pk,m,sig)
    else:valid=gp5.Reference(PROFILES[profile],pk).verify(m,sig)
    check(valid,'rejected '+str(profile))
def main(directories):
    # Keep the upstream Python verifier and use the same independent
    # PyCryptodome Keccak primitive as the GP5 Python implementation.
    hashfn=lambda x:keccak.new(data=x,digest_bits=256).digest()
    for n in (0,1,53,57,62,66,74,82,120,121,135,136,137,340,842):
        m=bytes(k%256 for k in range(n))
        check(hashfn(m)==sphincs.keccak256(m),'independent primitive mismatch')
    sphincs.keccak256=hashfn
    hashes={}
    for profile,size in SIZES.items():
        step=80+size
        fx=(ROOT/f'fixtures/same-{profile}.raw').read_bytes()
        check(len(fx)==64*step,'fixture size')
        check(len({fx[k:k+40] for k in range(0,len(fx),step)})==64,'unique keys')
        messages=[fx[k+40:k+80] for k in range(0,len(fx),step)]
        if profile==1:expected=messages
        check(expected==messages and len(set(messages))==64,'matched batch messages')
        for i in range(0,len(fx),step):verify(profile,fx[i:i+step])
        for directory in directories:
            path=Path(directory)
            cfg=json.loads((path/'settings.json').read_text())
            n=cfg['samples_per_seed']
            records=(path/f'signed-{profile}.raw').read_bytes()
            check(len(records)==len(cfg['seeds'])*n*step,'record length')
            with (path/'native.csv').open() as f:values=list(csv.DictReader(f))
            lookup={(int(t['seed']),int(t['message']),t['build']):t for t in values if int(t['id'])==profile}
            for i in range(0,len(records),step):
                rec=records[i:i+step]
                seed=cfg['seeds'][i//step//n]
                msg=i//step%n
                check(rec[40:80]==bytes(range(36))+(int.from_bytes(bytes(range(36,40)),'big')^msg).to_bytes(4,'big'),'message order')
                for mode in ('original','tuned'):
                    row=lookup[seed,msg,mode]
                    check(hashlib.sha256(rec).hexdigest()==row['sha256'],'measurement digest')
                    check(int(row['bytes'])==size,'signature size recorded')
                verify(profile,rec)
            h=hashlib.sha256(records).hexdigest()
            check(hashes.setdefault(profile,h)==h,'CPU signatures differ')
        print(profile,'verified 64 distinct-key fixtures and',n*len(cfg['seeds']),'timed records per directory. SHA-256',h)
if __name__=='__main__':
    if len(sys.argv)<2:raise SystemExit('Pass one or more data directories')
    main(sys.argv[1:])
