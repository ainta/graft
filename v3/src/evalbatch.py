import exact as e,sys,json,time,os,hashlib
from pathlib import Path
def certpath(geom,ell,J):
    s=json.dumps([geom,ell,J])
    return e.BASE/'work'/'cert'/f'{hashlib.sha256(s.encode()).hexdigest()[:24]}.json'
def obtain(geom,ell=33981680,J=13):
    f=certpath(geom,ell,J)
    if f.exists():
        y=json.load(f.open())
        y['tiers']={int(k):v for k,v in y['tiers'].items()}
        assert list(geom)==y['geom'] and (ell,J)==(y['ell'],y['J'])
        return y
    y=e.job(geom,ell,J)
    f.parent.mkdir(exist_ok=True)
    tmp=f.with_suffix(f'.{os.getpid()}.tmp')
    tmp.write_text(json.dumps(y))
    tmp.replace(f)
    e.nwords.cache_clear()
    return y
if __name__=='__main__':
    tag,J,*ids=sys.argv[1:]
    geom=e.load(tag)
    for i in ids:
        t=time.time()
        g=geom(i)
        y=obtain(g,J=int(J))
        print(i,g[:4],*[round(e.log2(y['den'])-e.log2(y['tiers'][k][2 if k else 0]),5) for k,b in e.TIERS],y['tiers'][40][3],round(time.time()-t,1),flush=True)
