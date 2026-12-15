"""Extract a short list with dual numerical checks. All choices are explicit.
The canonical parameters file contains the graph coordinates, no search history required.
"""
import json,sys,math
from export import card,obtain,save,row,ROOT,compile_constants
from proofsearch import assess
CANDIDATES=[
 # id, name, (h,L,u,r,c,guard depths,e), WOTS tree height, chains, radix, longer chains, target
    (61, 'Short', (22, 6, 5, 13, [1, 2, 2, 2, 2, 2, 3], [6], 5), 22, 33, 28, 16, 310),
    (62, 'Swift', (23, 4, 5, 24, [0, 1, 2, 3, 4], [4], 4), 23, 46, 11, 3, 177),
    (63, 'Balanced', (23, 5, 6, 16, [1, 1, 2, 2, 2, 3], [5], 4), 23, 46, 11, 3, 163),
    (64, 'Verify', (24, 4, 5, 18, [0, 0, 0, 1, 4, 4, 4], [4, 4, 4], 4), 23, 64, 5, 42, 104),
    (65, 'Verify-Fast', (23, 4, 5, 19, [0, 0, 0, 1, 4, 4, 4], [4, 4, 4], 4), 23, 67, 5, 16, 105),
    (67, 'Core', (23, 5, 4, 19, [0, 1, 1, 1, 1, 2], [5], 2), 23, 54, 7, 41, 133),
    (68, 'Relay', (23, 5, 4, 19, [0, 1, 1, 1, 1, 2], [5], 2), 22, 54, 7, 41, 133),
]
def make(idx,name,p):
    y=obtain(p.geom,J=13)
    z=p.audit(y)
    _,_,g=assess(z,str(idx))
    # Round *up* to a convenient denominator, keep exact integer rate tests.
    g=max(g,z['grind'])
    g=(g+15)//16*16
    if g*z['challenge_domain']>=2**256:g=max(z['grind'],assess(z,str(idx))[2])
    z=p.audit(y,g)
    row(name,z)
    return dict(id=idx,name=name,certificate=z,moments=y)
if __name__=='__main__':
    from wallet import wallet
    (ROOT/'work').mkdir(exist_ok=True)
    (ROOT/'result').mkdir(exist_ok=True)
    profiles=[make(i,name,card(g,*w)) for i,name,g,*w in CANDIDATES]
    save(profiles)
    wallets=[wallet(i,h,h,True) for i,h in [(61,14),(62,15),(67,15)]]
    save(wallets,'wallet')
    (ROOT/'native/params.inc').write_text(compile_constants(profiles+wallets))
