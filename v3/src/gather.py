import json,sys
from collections import defaultdict
from math import prod
def emit(data,k):
    by=defaultdict(list)
    for j,(_,row) in enumerate(k):
        h,L,u,r,i=map(int,row[:5])
        by[i].append((j,h,u,r))
    for i,rows in by.items():
        L,gg,sk,v,m,n,e,c,pos=data[i]
        if prod(x+1 for x in c)>1600000:continue
        print(L,e,len(c),len(rows),*c,*pos,*(v for r in rows for v in r))
if __name__=='__main__':
    tag=sys.argv[1] if len(sys.argv)>1 else ''
    emit(json.load(open(f'work/{tag}all.json')),json.load(open(f'work/{tag}keep.json')))
