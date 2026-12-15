"""Summaries of the native measurements and deterministic work checks."""
from choices import choice,here,profiles,charge
from statistics import median,mean
from math import ceil
def logread(path):
    lines=[line.split() for line in path.read_text().splitlines()]
    key=next(x for x in lines if x[0]=='key')
    build=next((x for x in lines if x[0]=='build'),None)
    restore=next(x for x in lines if x[0]=='restore')
    assert lines[-1][0]=='complete'
    data=[list(map(float,x[1:])) for x in lines if x[0]=='sample']
    assert len(data)==int(lines[-1][1])
    return key,build,restore,data
def summarize(id_,paths=None):
    title,g,sections,c=choice(id_)
    ch=charge(g,sections)
    observations=[]; keys=[]; setup=[]; misses=[]
    for path in paths or [here/f'build/{id_}.log']:
        k,b,r,rows=logread(path)
        assert int(k[1])==id_ and int(k[3])==c['kg']
        assert (int(r[2]),int(r[3]))==(c['bytes'],c['V'])
        keys.append(float(k[4])*1e3)
        if b:setup.append(float(b[3]))
        for z in rows:
            i,index,branch,perm,dev,host,miss,gen,fill,sv,pv,cm,cl,ci,ct=z[:15]
            assert perm==c['static']+sum(x+1+(1-int(x)%2) for x in (cm,cl,ci))
            assert int(index)>>(g['h']-sections[-1][0])==branch
            if miss:
                assert gen==c['mid']+sections[-1][1]['sign']+ct+1+1-int(ct)%2
                misses.append(1e3*(dev+host+fill))
            observations.append((1e3*(dev+host),sv*1e6,pv*1e6,perm))
    dev,sv,pv,perm=zip(*observations)
    return dict(id=id_,tag=g['tag'],n=len(dev),bytes=c['bytes'],V=c['V'],kg=c['kg'],cold=ceil(c['cold']),
             warm=ceil(c['warm']),observed=round(mean(perm)),cache=c['cache'],prep=ceil(c['prep']),
             SU=round(159-__import__('math').log2(float(ch['checks'][0]['usage'])),4),
             MU=round(144-__import__('math').log2(float(ch['checks'][-1]['usage'])),4),
             kg_ms=round(median(keys),3),prep_s=round(median(setup),3) if setup else None,
             miss_ms=round(median(misses),3) if misses else None,sign_ms=round(median(dev),3),
             p95_ms=round(sorted(dev)[ceil(len(dev)*.95)-1],3),
             s_us=round(median(sv),2),v_us=round(median(pv),2))
if __name__=='__main__':
    first=True
    for id_,*_ in profiles:
        if not (here/f'build/{id_}.log').exists():continue
        r=summarize(id_)
        if first:print(*r.keys());first=False
        print(*r.values())
