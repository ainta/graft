"""Recompute the transaction and local verifier summary without invoking any chain."""
from pathlib import Path
import csv,hashlib,json,statistics
import rlp
D=Path(__file__).resolve().parents[1]/'result'
def summarize(t):
    i=t['id']
    raw=list(csv.DictReader((D/'evm'/f'p{i}.csv').open()))
    assert len(raw)==16
    def vals(k):return [int(r[k]) for r in raw]
    def unique(k):
        a=set(vals(k))
        assert len(a)==1,(k,a)
        return a.pop()
    assert vals('i')==list(range(16)) and unique('id')==i and unique('sig_bytes')==t['bytes']
    x={'id':i, 'name':t['name']}
    x.update({k:unique(k) for k in ['sig_bytes','code_bytes','calls_including_key','permutations_including_key',
        'proof_frame_bytes','other_frame_bytes','content_bytes','wire_bytes','floor','max_gas']})
    assert (t["verify_perm"]+1,t["verify_calls"]+1)==(x["permutations_including_key"],x["calls_including_key"])
    contract=bytes.fromhex((D/'evm'/f'p{0 if i==1 else i}.hex').read_text())
    assert len(contract)==x['code_bytes']<=24576
    x['code_sha256']=hashlib.sha256(contract).hexdigest()
    tx=(D/'frames'/f'p{i}.rlp').read_bytes()
    assert tx[0]==6 and len(tx)==x['wire_bytes']
    frames=rlp.decode(tx[1:])[4]
    assert len(frames)==3 and len(frames[0][5])==104+x['sig_bytes']
    assert sum(len(rlp.encode(f)) for f in frames)==x['content_bytes']
    assert x['max_gas']==x['floor']==12000+64*x['content_bytes']
    assert max(vals('standard_limit'))<x['floor'] and unique('state_limit')==0
    x['illustrative_native']=25.5*x['permutations_including_key']
    assert all(float(r['illustrative_native'])==x['illustrative_native'] for r in raw)
    for k in ('pure_exec','standard_limit','abi_exec'):
        if raw[0][k]:
            z=vals(k)
            x[k]={'min':min(z),'median':statistics.median(z),'max':max(z)}
    assert x['pure_exec']['max']<=105000
    return x
if __name__=='__main__':
    if not __debug__:raise SystemExit('Requires Python assertions')
    rr=[summarize(t) for t in json.loads((D/'timing.json').read_text())]
    assert len(rr)==12
    for x in rr:print(x['id'],x['wire_bytes'],x['floor'],x['pure_exec']['median'],x['illustrative_native'])
    (D/'evm.json').write_text(json.dumps(rr,indent=2)+'\n')

