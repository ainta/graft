"""Scan graphs for counter-free signing. Candidate filtering only."""
import search_dual as scan
from universal import *
from subprocess import run
def get_data():
    scan.compile_fast()
    info=[]
    with open(here/'build/fixed-search.in','w') as data:
        for L,c,e,rows in scan.list_cases(expanded=True):
            print(L,e,len(c),len(rows),*c,*([L]*(len(c)-L)),file=data)
            for h,u,r,lab,V,G,bits in rows:
                print(len(info),h,u,r,file=data);info.append((h,u,r,L,c,e,lab,V,G,bits))
    print('outer',len(info),flush=True)
    with open(here/'build/fixed-search.in') as source,open(here/'build/fixed-search.out','w') as dest:
        run([str(here/'build/search-dual')],stdin=source,stdout=dest,check=True)
    keep=[]
    with open(here/'build/fixed-search.out') as lines:
        for line in lines:
            i,mu1,mu,_,m=map(float,line.split())
            if mu<159.5:continue
            h,u,r,L,c,e,l,v,w,d=info[int(i)]
            keep.append([w,h,u,r,L,c,e,l,v,mu])
    print('feasible',len(keep),flush=True)
    (here/'build/fixed-search.json').write_text(json.dumps(keep)+'\n')
    return keep
@lru_cache(None)
def wots(z):
    out=[]
    for dw in range(168,191):
        q=W(z,1000,dw); base=q['base'];f=q['long']
        caps=(base-1,)*(z-f)+(base,)*f
        cn=counts(caps)
        for b in [162,163,164,165]:
            T=next((i for i,n in enumerate(cn) if n>=1<<b),None)
            if T is None:continue
            out.append((T,q['leaf'],T+1+(32+21*z)//136+1,q['sign']+q['T']-T,base,f,float(F(1<<159,cn[T]))))
    return out
def rank(keep):
    for h0 in [24,25,26]:
        for sz in [6300,6500,6620,6772,6870,7020]:
            for vmax in [840,895,925,960,999]:
                best=None
                for work,h,u,r,L,c,e,l,v,mu in keep:
                    if h!=h0:continue
                    z=((sz-39)*8//162-h-l)//3
                    if z<40 or z>60:continue
                    for T,leaf,V,sign,base,f,eta in wots(z):
                        if v+h+2+3*V>vmax or .26+3*eta+2**(159-mu)>=1:continue
                        warm=4+work+2*sign+64*(leaf+1)
                        size=39+up((l+h+3*z)*162,8)
                        if best is None or warm<best[0]:
                            best=(warm,size,v+h+2+3*V,u,r,L,''.join(map(str,c)),e,work,z,base,f,T,round(mu,3))
                if best:print(h0,sz,vmax,*best,flush=True)
if __name__=='__main__':
    rank(json.loads((here/'build/fixed-search.json').read_text()) if '--summary' in sys.argv else get_data())
