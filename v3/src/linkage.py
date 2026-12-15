"""Cross-check the model, public theorems, and every parameter shipped.
Intended to catch accidental drift. The Lean kernel checks the proofs themselves.
"""
import json,re,sys
from pathlib import Path
from export import compile_constants
from certificate import *
ROOT=Path(__file__).resolve().parents[1]
L=ROOT/'lean'
UP=ROOT/'upstream/current'
def text(p):return p.read_text(encoding='utf-8')
def game():
    for name in ['Costs','SignatureScheme','RandomPermutationModel','Correctness']:
        assert (UP/(name+'.lean')).read_bytes()==(L/'Upstream/Model'/(name+'.lean')).read_bytes(),name
    a,b=[text(q/'SufCma.lean') for q in [L/'Upstream/Model',UP]]
    def prefix(src):
        # Strip explanatory comments. The name of the query-count argument changed.
        src=src[:src.index('noncomputable def advantage')]
        src=re.sub(r'/\-.*?\-/','',src,flags=re.S)
        return re.sub(r'\s+',' ',src.replace('countingMode','mode')).strip()
    assert prefix(a)==prefix(b)
    start='noncomputable def advantage'
    scope=b[b.index(start):b.index('end leanSphincs.Model')].strip()
    assert scope in text(L/'Graft/CurrentModel.lean')
    assert (UP/'sphincs.py').read_bytes()==(ROOT/'upstream/sphincs.py').read_bytes()
    print('Checked upstream public model and reference verifier files at',text(UP/'COMMIT').strip())
def params(s):
    n=s['id'];z=s['certificate'];p=z['params'];profile='p'+str(n)
    t=text(L/'Graft/MatchedProfiles.lean')
    if 'parent' in s:
        t=text(L/'Graft/WalletSetup.lean')
        parent=s['parent']
        assert f'def {profile} : Profile := {{ p{parent} with h := {p["h"]}, grind := {z["grind"]}, version := {n} }}' in t
        a=all_profiles[parent]['certificate']
        assert p|{'a':a['params']['a'],'h':a['params']['h']}==a['params']
        assert a['tree_bottom']==z['tree_bottom']
        ts=text(L/'Graft/Wallet.lean')
        c=ts[ts.index('namespace Current'):];q=130687
        tiers=[(0,159),(10,154),(20,148),(30,144),(40,140)]
    elif n==68:
        assert 'def p68 : Profile := { p67 with b := 1, version := 68 }' in text(L/'Graft/RelaySetup.lean')
        a=all_profiles[67]['certificate']
        assert p|{'a':23}==a['params'] and p['a']==22 and z['tree_bottom']==1
        assert z['grind']==a['grind']
        ts=c=text(L/'Graft/Relay.lean');q=33981680
        tiers=TIERS
    else:
        t=t.split('def '+profile+' : Profile where\n',1)[1].split('\n\n',1)[0]
        keys={x.split(' := ')[0].strip():x.split(' := ')[1].strip() for x in t.splitlines()}
        r={k:str(p[k]) for k in ('h','u','L','r','e','z','T','bits')}
        r.update({'b':str(z['tree_bottom']),'g':str(len(p['pos'])),'grind':str(z['grind']),'version':str(n),
            'cap i':str(p['c'])+'[i.val]?.getD 0','pos i':str(p['pos'])+'[i.val]?.getD 0',
            'W i':f"if i.val < {p['z']-p['long']} then {p['base']-1} else {p['base']}"})
        assert keys==r,(keys,r)
        ts=text(L/'Graft/Correctness.lean')
        c=text(L/'Graft/Current.lean');q=33981680
        tiers=TIERS
    assert z['requests']==q and z['public_key']==40 and z['message_bytes']==40 and z['seed']==32
    assert f'theorem sizes_{profile} : (key {profile}).size = 40 ∧ (signature {profile}).size = {z["speeds"]["bytes"]}' in ts
    assert [(x['log_users'],x['target']) for x in z['checks']]==tiers
    for nb,b in tiers:
        name=f'many_{profile}_{nb}' if nb else f'single_{profile}'
        u=f'(2^{nb})' if nb else '1'
        mode='{.direct,.sign,.verifier}' if nb else '{.direct,.verifier}'
        expected=f'theorem {name} : Dec14.StronglyUnforgeable (Wire.scheme {profile} (by decide)) {u} {q:_} {mode} {b} :='
        assert expected in ' '.join(c.split()),expected
    print(n,s['name'],'verified agreement on parameters, sizes and five game statements.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Requires Python assertions')
    game()
    profs=[q for f in ('parameters','wallet') for q in json.load(open(ROOT/f'result/{f}.json'))['profiles']]
    all_profiles={q['id']:q for q in profs}
    assert len(all_profiles)==len(profs)
    assert compile_constants(profs)==text(ROOT/'native/params.inc')
    for n in (61,62,63,64,65,67,68,71,72,77):params(all_profiles[n])
