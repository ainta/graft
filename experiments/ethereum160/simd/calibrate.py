"""Pick an Arm schedule on disjoint inputs, before any reported measurements."""
import csv, statistics, json, os, math, sys
from pathlib import Path
from contextlib import ExitStack
from measure import Worker, IDS
def rates(data):
    rows=list(csv.DictReader((data/'kernels.csv').open()))
    v={}
    for row in rows:v.setdefault(int(row['mode']),[]).append(float(row['ns_per_state']))
    assert all(len(x)==9 and min(x)>0 for x in v.values())
    m={k:statistics.median(x) for k,x in v.items()}
    choose=lambda keys:min(keys,key=lambda k:m[k])
    # Modes -1 and -2 each evaluate a single sponge. Mode -3 is the first
    # dense SHA-3 schedule. Compare it separately as a diagnostic.
    return m,choose([-1,-2]),choose([k for k in m if 0<=k<100]),choose([k for k in m if k>=100])
def main(data):
    log={}
    cpus=[1,2,3,4] if hasattr(os,'sched_setaffinity') else []
    with ExitStack() as stack:
        workers={kind:Worker(kind,stack,cpus) for kind in ('neon','mixed')}
        for w in workers.values():w.pin(4)
        for i,p in enumerate(IDS):
            keys=[workers[kind].call('key',p,181,4)[3] for kind in (['mixed','neon'] if i%2 else workers)]
            assert keys[0]==keys[1]
        for w in workers.values():w.pin(1)
        with (data/'pilot.csv').open('w',newline='') as f:
            out=csv.writer(f);out.writerow(['build','id','index','sign_s','verify_s','batch_s'])
            for j in range(14):
                for i,p in enumerate(IDS):
                    records=set()
                    for kind in (['mixed','neon'] if (i+j)%2 else workers):
                        w=workers[kind]
                        s,v,steps,unused,_,record=w.call('sample',p,1000+j,16)
                        b,_=w.call('group',p,(j%4)*16,1)
                        records.add((record,int(steps)-int(unused)))
                        out.writerow([kind,p,1000+j,s,v,b])
                        if j>=2:
                            for metric,value in enumerate([s,v,b]):
                                log.setdefault((kind,p,metric),[]).append(float(value))
                    assert len(records)==1
    score=lambda kind:math.exp(statistics.mean(math.log(statistics.median(log[kind,p,m])) for p in IDS for m in range(3)))
    scores={k:score(k) for k in ('neon','mixed')}
    choice=min(scores,key=scores.get)
    (data/'choice.json').write_text(json.dumps({'pilot_geometric_mean_s':scores,'selection':choice},indent=2)+'\n')
    print(choice)
if __name__=='__main__':
    data=Path(sys.argv[2])
    if sys.argv[1]=='rates':
        m,one,two,eight=rates(data)
        (data/'rates.json').write_text(json.dumps({'ns_per_state':m,'one':one,'two':two,'eight':eight},indent=2)+'\n')
        print(one,two,eight)
    else:main(data)
