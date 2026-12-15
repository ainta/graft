"""Joint WOTS, graph and Merkle tree ranking. Exports *untrusted* candidates.
No screened moment values are used in the final rational certificate.
"""
from pathlib import Path
import json,sys,math
import numpy as np
from math import ceil,log2
from itertools import accumulate
from functools import lru_cache
root=Path(__file__).resolve().parents[1]
@lru_cache(None)
def wtable(z,base,j):
    co=[1]
    for cap in (base-1,)*(z-j)+(base,)*j:
        d=list(accumulate(co,initial=0))
        co=[d[min(k+1,len(co))]-d[max(k-cap,0)] for k in range(len(co)+cap)]
    return co
def leafs(z,base,j):return (base-1)*z+j+(21*z+135)//136+(32+21*z)//136+2
def repairs(a,leaf):
    levels=list(range(max((a-20)%3,a-20),a,3))
    v=u=0
    for i in range(a):
        u=0 if i in levels else 2*u+1 if i else leaf-1
        v+=u
    return v
def wmake(nbits=162):
    ws=[]
    for z in range(23,77):
        have=set()
        for ent in [159.12,159.30,159.43,159.50,159.60,159.85,160,160.1,160.3,160.6,161,162,163,164]:
            if 2**(159-ent)+2**(160-nbits)>=.995:continue
            a=int(2**(ent/z))
            j=next(i for i in range(z+1) if a**(z-i)*(a+1)**i>=2**ent)
            if (a,j) in have:continue
            have.add((a,j))
            co=wtable(z,a,j);D=sum(co)
            dw=log2(D)
            L=leafs(z,a,j)
            if L<<20>5500000000:continue
            seen=set()
            for g in [100,150,200,300,450,650,900,1400,2000,3000,4500,6300,9000,13000,20000,30000,45000,65000,90000,130000,200000,330000,560000,920000,1300000]:
                T=next((t for t,x in enumerate(co[:(len(co)+1)//2]) if x*g>=D),None)
                if T is None or T in seen:continue
                seen.add(T)
                V=T+1+(32+21*z)//136+1
                S=math.ceil(z*21/136)+len(co)-1-T+D/co[T]
                ws.append([z,a,j,T,L,V,S,dw])
    return np.array(ws)

def graphs(tag):
    pairs=np.loadtxt(root/f'work/{tag}pairs13')
    keep=json.load(open(root/f'work/{tag}keep.json'))
    raw=np.array([x[1] for x in keep],dtype=np.float64)
    head=raw[pairs[:,0].astype(int)]
    # index,h,L,u,r,geom,V,length,G,logD,mean,centered,unctr
    a=np.column_stack((pairs[:,0],head[:,:9],pairs[:,1:4]))
    return a[np.isfinite(a).all(axis=1)]
def prune(data,c,l,v):
    ix=np.lexsort((c,v,l))
    best=np.full(1500,1.e30); keep=[]
    for j in ix:
        w=int(v[j])
        if c[j]<best[w]:
            keep.append(j)
            best[w:]=np.minimum(best[w:],c[j])
    return data[keep]
def short(tag,out,nbits=162,kgmax=4150000000,extra=0.0):
    # For each query budget we only need the largest and smallest population,
    # plus a check of every intermediate tier in the exact stage.
    allg=graphs(tag);ws=wmake(nbits)
    print('screen',len(allg),len(ws))
    output=[]
    for a in range(20,24):
        xt=allg[allg[:,1]>=a]
        i,h,L,u,r,num,v,l,g,d,s,mc,m=xt.T
        base=(g+1)*2**(h-a)
        # proxy for the ideal budget; exact verification accounts for all terms
        tg=np.maximum(1.,np.maximum(2.**(160.-s),2.**(144.009+extra-m)))
        mx=2.**(256-d)
        tg=mx/np.maximum(1,np.floor(mx/tg))
        c=base+tg
        mask=(c<3900000)&(mx>100)&(mx*2.**(m-144)>.5)
        g0=prune(xt[mask],c[mask],l[mask],v[mask])
        # Also keep a set optimized with different trial weights.
        for t in [.12,9.]:
            g0=np.vstack((g0,prune(xt[mask],(base+t*tg)[mask],l[mask],v[mask])))
        ix=np.unique(g0[:,0],return_index=True)[1]
        g0=g0[ix]
        i,h,L,u,r,num,v,l,g,d,s,mc,m=g0.T
        base=(g+1)*2**(h-a);mx=2.**(256-d)
        good=ws[ws[:,4]*2**a<=kgmax]
        print(a,'graph',len(i),'wots',len(good),flush=True)
        # Minimize over word families at fixed length and verification cost,
        # using the mode that determines the acceptance threshold.
        if not len(good):continue
        z,basew,j,T,leaf,V,S,dw=good.T
        repair=np.array([repairs(a,int(q)) for q in leaf])
        su=2.**159/(1.-2.**(160-nbits)-2.**(159-dw))
        score=S+repair
        for p,I in enumerate(i):
            need=np.ceil(np.maximum(1,np.maximum(su*2.**(-s[p]),2.**(144.008+extra-m[p]))))
            copies=np.floor(mx[p]/need)
            sign=score+base[p]+mx[p]/np.maximum(1.,copies)
            size=32+np.ceil((z+l[p])*nbits/8)
            verify=V+v[p]
            ok=(copies>=1)&(sign<3620000)&(size<4900)&(verify<1110)
            if not ok.any():continue
            # collapse into short-list by simultaneous three-axis dominance
            for z0 in np.unique(z[ok]):
                cand=np.nonzero(ok&(z==z0))[0]
                cand=cand[np.lexsort((sign[cand],verify[cand]))]
                b=np.minimum.accumulate(sign[cand]); keep=cand[np.flatnonzero(np.r_[True,b[1:]<b[:-1]])]
                for q in keep:
                  output.append([size[q],verify[q],sign[q],a,I,z[q],basew[q],j[q],T[q],need[q],leaf[q]*2**a,nbits])
            if len(output)>205000:
                x=np.asarray(output);output=prune(x,x[:,2],x[:,0],x[:,1]).tolist()
        if output:
            x=np.array(output);output=prune(x,x[:,2],x[:,0],x[:,1]).tolist()
            print(len(output),flush=True)
    X=np.array(output)
    np.save(root/f'work/{out}.npy',X)
    show(X)
def show(X):
    for s,v,c in [(3192,914,3493434),(4484,917,79088),(3796,530,582218),(4500,328,2785997),(4762,343,991563),(3500,400,350000),(4000,399,192000),(4000,917,79088),(3550,500,200000),(3500,700,110000)]:
        y=X[(X[:,0]<=s)&(X[:,1]<=v)&(X[:,2]<=c)]
        print('target',s,v,c,len(y),*[list(map(int,y[np.argmin(y[:,j]),:5])) for j in [0,1,2] if len(y)])
if __name__=='__main__':
    short(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:]))
