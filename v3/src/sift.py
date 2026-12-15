import sys,json,numpy as np
from gather import emit
tag=sys.argv[1]
data=json.load(open(f'work/{tag}all.json'))
rows=np.loadtxt(f'work/{tag}first.dat',ndmin=2)
keep=[[1,row.tolist()] for row in rows]
json.dump(keep,open(f'work/{tag}keep.json','w'))
from contextlib import redirect_stdout
with open(f'work/{tag}jobs','w') as f,redirect_stdout(f):emit(data,keep)
