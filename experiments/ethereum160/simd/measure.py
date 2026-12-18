#!/usr/bin/env python3
"""Paired original/tuned native measurements with a balanced treatment order."""
import argparse, csv, hashlib, itertools, json, os, platform, random, statistics, subprocess
from pathlib import Path
from contextlib import ExitStack

IDS=(1,72,77)
SIZES={1:6772,72:3799,77:3819}
STEPS={1:920,72:567,77:391}
SEEDS=(0,37,93)

def orders(treatments, count, seed):
    """A Williams square balances positions and ordered neighbors in each full block."""
    n=len(treatments)
    assert n%2==0
    pattern=[0]+[i//2+1 if i%2==0 else n-1-i//2 for i in range(n-1)]
    assert sorted(pattern)==list(range(n))
    randomizer=random.Random(seed)
    for start in range(0,count,n):
        cols=treatments[:];randomizer.shuffle(cols)
        order=list(range(n));randomizer.shuffle(order)
        for row in order[:min(count-start,n)]:
            yield [cols[(row+col)%n] for col in pattern]

def digest(data):
    return hashlib.sha256(data).hexdigest()

class Worker:
    def __init__(self,exe,stack,cpus):
        self.cpus=cpus
        self.proc=stack.enter_context(subprocess.Popen([str(Path('.build')/exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1))
        stack.callback(self.stop)
        self.pin(1)
        line=self.proc.stdout.readline()
        if not line.startswith('ready '):
            raise RuntimeError(exe+' failed the fixture tests')
        self.width=int(line.split()[1])
    def pin(self,n):
        if self.cpus:
            os.sched_setaffinity(self.proc.pid,self.cpus[:n])
            assert os.sched_getaffinity(self.proc.pid)==set(self.cpus[:n])
    def stop(self):
        self.proc.stdin.close()
        if self.proc.wait(timeout=20):
            raise RuntimeError('worker did not exit normally')
    def call(self,op,*args):
        print(op,*args,file=self.proc.stdin,flush=True)
        line=self.proc.stdout.readline().split()
        if not line: raise RuntimeError('worker exited at '+str((op,*args)))
        return line

def out(stack,path,names):
    writer=csv.writer(stack.enter_context(path.open('w',newline='')))
    writer.writerow(names.split())
    return writer

def run(a):
    dst=Path(a.output);dst.mkdir(parents=True,exist_ok=True)
    seed_ids=SEEDS[:1] if a.quick else SEEDS
    cpus=[] if not hasattr(os,'sched_setaffinity') else list(map(int,a.cpus.split(',')))
    n=4 if a.quick else 80
    settings={'samples_per_seed':n,'seeds':list(seed_ids),'verification_repeats':16,
              'pinned_cpus':cpus,'machine':platform.machine(),'kernel':platform.release()}
    with ExitStack() as stack:
        workers={key:Worker(exe,stack,cpus) for key,exe in [('original','original'),('tuned',a.tuned)]}
        modes=list(itertools.product(IDS,workers))
        settings['widths']={k:v.width for k,v in workers.items()}
        (dst/'settings.json').write_text(json.dumps(settings,indent=2)+'\n')
        print('Fixture tests passed',settings['widths'],flush=True)
        keylog=out(stack,dst/'keygen.csv','seed threads repetition order id build seconds permutations cache_bytes pk')
        singles=out(stack,dst/'native.csv','seed message order id build sign_s verify_s sign_permutations unused_lanes verify_permutations bytes sha256')
        groups=out(stack,dst/'group.csv','trial start order id build mode seconds permutations')
        records={i:stack.enter_context((dst/f'signed-{i}.raw').open('wb')) for i in IDS}
        for sn,seed in enumerate(seed_ids):
            pub={}
            def setup(nt,repeat):
                for w in workers.values():w.pin(nt)
                for rep,row in enumerate(orders(modes,repeat,160+sn+nt*32)):
                    for rank,(profile,mode) in enumerate(row):
                        dt,p,cache,pk=workers[mode].call('key',profile,seed,nt)
                        assert float(dt)>0 and len(pk)==80
                        assert pub.setdefault(profile,pk)==pk
                        keylog.writerow([seed,nt,rep,rank,profile,mode,dt,p,cache,pk])
                print('Key generation complete',seed,nt,'core(s)',flush=True)
            if not a.quick:setup(4,4)
            setup(4 if a.quick else 1,1)
            for w in workers.values():w.pin(1)
            for i,row in enumerate(orders(modes,n+2,432+sn)):
                index=80+i if i<2 else i-2
                match={}
                for rank,(profile,mode) in enumerate(row):
                    dt,vt,steps,extra,vp,record=workers[mode].call('sample',profile,index,16)
                    data=bytes.fromhex(record)
                    msg=bytes(range(36))+(int.from_bytes(bytes(range(36,40)),'big')^index).to_bytes(4,'big')
                    assert data[:40].hex()==pub[profile] and data[40:80]==msg
                    assert len(data)==80+SIZES[profile] and int(vp)==STEPS[profile]
                    assert float(dt)>0 and float(vt)>0 and 0<=int(extra)<=4*(max(2,workers[mode].width)-1)
                    pair=(data,int(steps)-int(extra))
                    if match.setdefault(profile,pair)!=pair:
                        raise RuntimeError('signature or logical count mismatch '+str((profile,seed,index)))
                    singles.writerow([seed,index,rank,profile,mode,dt,vt,steps,extra,vp,SIZES[profile],digest(data)])
                if i>=2:
                    for profile in IDS:records[profile].write(match[profile][0])
                if i==1 or (i-1)%20==0:print('Signed and compared',seed,i-1,flush=True)
        opts=[(p,'original','serial') for p in IDS]+[(p,'tuned',m) for p in IDS for m in ['serial','wide']]
        rng=random.Random(1160)
        # A random cyclic Latin square and its reversal balance forward
        # and reverse pairs. Four groups each have distinct keys and messages.
        for trial in range(8 if a.quick else 108):
            if trial%18==0:
                rng.shuffle(opts)
                shifts=list(range(9));rng.shuffle(shifts)
            sh=shifts[trial%9]
            row=opts[sh:]+opts[:sh]
            if trial%18>=9:row=row[::-1]
            start=16*(trial%4)
            for rank,(profile,mode,kind) in enumerate(row):
                dt,calls=workers[mode].call('group',profile,start,int(kind=='wide'))
                assert float(dt)>0 and int(calls)==16*STEPS[profile]
                groups.writerow([trial,start,rank,profile,mode,kind,dt,calls])
    for name in ['native','group']:
        with (dst/(name+'.csv')).open() as f:rows=list(csv.DictReader(f))
        for p in IDS:
            for mode in workers:
                r=[x for x in rows if x['id']==str(p) and x['build']==mode]
                med=lambda k,source:statistics.median(float(x[k]) for x in source)
                if name=='native':
                    r=[x for x in r if int(x['message'])<80]
                    print(p,mode,'ms and us',round(1000*med('sign_s',r),4),round(1e6*med('verify_s',r),3))
                else:
                    for kind in sorted(set(x['mode'] for x in r)):
                        t=[x for x in r if x['mode']==kind]
                        print(p,mode,kind,'group us',round(1e6*med('seconds',t),3))
    print('Finished. All keys, signatures and logical permutation counts match.',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output')
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--tuned',default='tuned')
    ap.add_argument('--cpus',default='1,2,3,4')
    run(ap.parse_args())
