"""Write pinned parameters and the C++ profile constants."""
from certificate import *
from exact import load
ROOT=Path(__file__).resolve().parents[1]
def compile_constants(profiles):
    def cpp(v):
        if isinstance(v,(tuple,list,bytes)):return '{'+','.join(map(cpp,v))+'}'
        if isinstance(v,str):return json.dumps(v)
        return str(v)
    def define(q):
        z=q['certificate'];s=z['speeds']
        p=Card(**{k:tuple(v) if isinstance(v,list) else v for k,v in z['params'].items()})
        return cpp([q['id'],q['name'],p.a,p.b,p.L,p.u,p.r,p.c,p.pos,p.e,p.W,p.T,z['word_count'],
            s['bytes'],s['seeds'],bytes.fromhex(z['message_limit']),bytes.fromhex(z['wots_limit']),
            s['cache'],s['keygen'],s['static'],s['verify']])
    return '// GP5. Generated from the GRAFT-160 integer certificate.\nconst std::vector<Parameters> profiles={\n  '+',\n  '.join(define(q) for q in profiles)+'\n};\n'
def save(profiles,name='parameters'):
    assert len({p['id'] for p in profiles})==len(profiles)
    obj=dict(family='GP5 / GRAFT-160',status='Classical ideal-permutation model. See lean/Audit.lean for the byte-level theorems. Numerical checks are independent.',
             baseline='ethereum/lean-sphincs@27c690a43fef4df2077002ab50bbbd0fd5c79f49',
             test='40-byte messages and public keys, 32-byte seed, 24-byte salt, two big-endian uint32 counters',
             profiles=profiles)
    (ROOT/'result'/f'{name}.json').write_text(json.dumps(obj,indent=2)+'\n')
    (ROOT/'native'/'params.inc').write_text(compile_constants(profiles))
if __name__=='__main__':
    names=sys.argv[1:] or ['result/parameters.json','result/wallet.json']
    profiles=[q for name in names for q in json.load(open(name))['profiles']]
    (ROOT/'native'/'params.inc').write_text(compile_constants(profiles))
