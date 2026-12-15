"""Rank the paper's pre-existing catalog by a rough verifier latency estimate.
Uses floating-point values only to propose new candidates."""
from inspect_data import *
h,L,u,r,k,v,lab,G,lg,s0,gr=X.T
su,mu=Y[:,1],Y[:,3]
need=np.maximum(1,np.maximum(2**(144.4-mu),2**(161-su)))
mx=2**(256-lg)
trials=mx/np.maximum(1,np.floor(mx/need))
ser=v-r*np.array([models[int(x)][6] for x in k])
cheap=(trials<90000)&(need<=mx)
def show(j,top=5):
 for i in j[:top]:
  print(i,*map(round,X[i,:8]),*(round(x[i],2) for x in [ser,lg,su,mu,G+trials,trials]),models[int(k[i])][6:])
if __name__=='__main__':
 for height in (23,24,25):
  for maximum in [143,153,164,174]:
   mask=(h==height)&(lab<=maximum)&cheap&(G+trials<85000)
   j=np.where(mask)[0]
   if not len(j):continue
   print('top',height,maximum)
   show(j[(v+ser+(G+trials)*.0015)[j].argsort()],3)
