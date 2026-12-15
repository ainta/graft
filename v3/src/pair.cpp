// Candidate ranking only. Selected candidates get a separate directed integer replay.
// Input is grouped by local word model with an arbitrary number of outer profiles.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
#include <map>
#include <array>
#include <tuple>
#include <iomanip>
#include <numeric>
#include <cassert>
using namespace std;
#ifndef MAXD
#define MAXD 17
#endif
#ifndef JOINT
#define JOINT 9
#endif
constexpr int K=MAXD, J=JOINT, Q=100, W=K+2, O=8;
double pm[O][Q+1][Q+1],choose[Q+1][Q+1],bias[31][Q+1];
constexpr int idx(int i,int j){return i<j?j*W+i:i*W+j;}
using Row=array<double,W*W>;
using Cell=array<double,W>;
struct Kernel{
   Cell A[W]{};
   vector<pair<int,double>> B[W*W];
   array<array<double,J+1>,J+1> M1[O][J+1]{},M2[O][J+1]{};
   int L,t,e,N;
   Kernel(int L,int e,const vector<int>& c,const vector<int>& pos):L(L),t(1<<L),e(e){
    int m=c.size(),sz=1;
    vector<int> strides(m);
    for(int i=0;i<m;i++){strides[i]=sz;sz*=c[i]+1;}
    // first build the number of words beneath every cap vector
    vector<int> f(sz);
    {vector<int> g(1+e);g[0]=1;
    for(int d=0;d<m;d++){
       vector<int> a(g.size()*(1+c[d]));
       for(int i=0;i<strides[d];i++)
        for(int q=0;q<=e;q++){
         int acc=0;
         for(int k=0;k<=c[d];k++){
           if(q>=k) acc+=g[i*(1+e)+q-k];
           a[(i+strides[d]*k)*(1+e)+q]=acc;
         }
        }
       g.swap(a);
    }
    for(int i=0;i<sz;i++)f[i]=g[i*(e+1)+e];}
    N=f.back();
    vector<long long> g(f.begin(),f.end()),s(f.begin(),f.end());
    for(auto& v:s)v*=v;
    for(int i=0;i<m;i++){
      int st=strides[i],per=st*(1+c[i]);
      for(int a=0;a<sz;a+=per)for(int z=a;z<a+per-st;z++){g[z]-=g[z+st];s[z]-=s[z+st];}
    }
    long long n=N;
    for(int z=0;z<sz;z++)if(f[z]&&(g[z]||s[z])){
      int x=z,rest[20],Y[O],b=0;
      for(int i=0;i<m;i++){rest[i]=(c[i]-x%(1+c[i]))*strides[i];x/=1+c[i];}
      x=z;
      for(int d=L-1;d>=0;d--){
         x+=rest[d];
         for(int k=L;k<m;k++)if(pos[k-L]==d+1)x+=rest[k];
         Y[d]=rest[d]?0:f[x]; b+=Y[d]<<(L-d-1);
      }
      double a=double(f[z])/(t*n),mult=double(g[z])/n,mult2=double(s[z])/(n*n),div=double(b)/(t*n);
      double p=1;
      for(int v=1;v<=K;v++){
         p*=a; double r=p*mult;
         for(int j=v;j<=K;j++){A[j][v]+=r;r*=div;}
         if(v>J)continue;
         for(int d=0;d<L;d++){
           double y=double(Y[d])/(t*n),other=div-y,pw=p;
           for(int w=0;w<=J-v;w++){
             double r1=pw*mult,r2=pw*mult2;
             for(int j=v+w;j<=J;j++){
                M1[d][j][v][w]+=r1;M2[d][j][v][w]+=r2;
                r1*=other;r2*=other;
             }
             if(!Y[d])break;
             pw*=y;
           }
         }
      }
    }
    for(int j=1;j<=K;j++)for(int v=1;v<=j;v++){
      A[j][v]=max(0.,A[j][v]*choose[j][v]);
      if(j<=J)for(int d=0;d<L;d++)for(int w=0;w<=j-v;w++){
        auto b=choose[j][v]*choose[j-v][w];
        M1[d][j][v][w]=max(0.,M1[d][j][v][w]*b);
        M2[d][j][v][w]=max(0.,M2[d][j][v][w]*b);
      }
    }
    assert(abs(A[1][1]*t*N-1.)<1e-4);
    for(int q=1;q<=J;q++)for(int k=0;k<=q/2;k++){
      int j=q-k;
      Row res{};
      if(k==0){
        for(int v=1;v<=j;v++)
        for(int w=0;w<=j-v;w++){
          if(!w)res[idx(v,0)]+=M2[0][j][v][w]/t;
          for(int d=0;d<L;d++){
            if(w)res[idx(v,w)]+=sqrt(M2[d][j][v][w]*M2[d][j][w][v])/(2<<d);
            else for(int x=1;x<=j-v;x++)if(d==0)res[idx(v,0)]+=M2[d][j][v][x]/t;
          }
        }
      }else{
        for(int v=1;v<=j;v++)for(int w=1;w<=k;w++){
          res[idx(v+w,0)]+=A[j][v]*A[k][w]/t;
          for(int d=0;d<L;d++)for(int x=0;x<=j-v;x++)for(int y=0;y<=k-w;y++)
            res[idx(v+y,w+x)]+=M1[d][j][v][x]*M1[d][k][w][y]/(2<<d);
        }
      }
      for(int x=0;x<W*W;x++)if(res[x]>0)B[idx(j,k)].push_back({x,res[x]});
    }
   }
};
struct Outer{int id,h,u,r;double F[Q+1]{},S[Q+1]{};};
int hi(int h){return h>=26?41:h==25?47:h==24?59:h==23?69:h==22?85:100;}
void evaluate(const Kernel& M,vector<Outer>& outer){
  int maxq=0,mr=0;double t=M.t;
  for(auto& a:outer){mr=max(mr,a.r);maxq=max(maxq,hi(a.h));}
  vector<vector<Outer*>> need(mr+1);
  for(auto& a:outer)need[a.r].push_back(&a);
  for(int s=1;s<=maxq;s++){
    int n=min(K,s);
    Cell prev{};prev.fill(1);
    Row P{};P.fill(1);
    int R=0;
    for(auto& a:outer)if(s<=hi(a.h))R=max(R,a.r);
    for(int r=1;r<=R;r++){
      Cell F{};Row V{};
      // Apply one outside step per unrelated visit. Only the prescreen clips
      // state indices at K. The exact implementation uses all states.
      for(int q=s;q>=1;q--){
        if(q<=n){
          double y=0;
          for(int i=1;i<=q;i++)y+=M.A[q][i]*prev[i];
          F[q]=y;
          if(q<=J){
            for(int k=0;k<=q/2;k++){
              int ix=idx(q-k,k); double z=0;
              for(auto [a,f]:M.B[ix])z+=f*P[a];
              V[ix]=z;
            }
          }else{
            double z=0;
            for(int i=1;i<=q;i++)z+=M.A[q][i]*P[idx(i,0)];
            V[idx(q,0)]=z*min(t,(double)q)/t;
          }
        }
        if(q>1){
         for(int j=1;j<=min(q-1,K-1);j++){
            prev[j]+= (prev[j+1]-prev[j])/t;
            double* a=P.data()+j*W;
            a[0]+=(a[W]-a[0])/t;
            int end=min(j,min(q-1,K-1)-j);
            for(int k=1;k<=end;k++){
               a[k]+=((k==j?2*a[W+k]:a[W+k]+a[k+1])-2*a[k])/t;
            }
         }
        }
      }
      for(int j=1;j<=n;j++)for(int k=max(1,J+1-j);k<=min(j,n-j);k++)
        V[idx(j,k)]=sqrt(V[idx(j,0)]*V[idx(k,0)]);
      P=V;prev=F;
      for(Outer* o:need[r])if(s<=hi(o->h)){
        int u=o->u;double O=1<<u;
        double f=0,g=0;
        for(int j=1;j<=n;j++){
          f+=pm[u][s][j]*F[j];
          double a=pm[u][s][j]/O;
          g+=a*V[idx(j,0)];
          if(j>=n)continue;
          double prob=pow(1-1/(O-1),s-j);
          if(u==1){if(s<=n&&s>j)g+=a*V[idx(j,s-j)];continue;}
          double sub=0;
          for(int k=1;k<=n-j;k++){
            prob*=double(s-j-k+1)/(k*(O-2));
            sub+=prob*V[idx(j,k)];
          }
          g+=a*(O-1)*sub;
        }
        o->F[s]=f;o->S[s]=g;
      }
    }
  }
  for(auto& o:outer){
    int h=o.h;double f=0,s=0,tail[Q+1]{},best=1,unc=1,p[Q+1]{};
    int bestcut=-1;
    for(int i=hi(h);i>0;i--){
      f+=bias[h][i]*o.F[i];
      tail[i-1]=f;
      p[i-1]=p[i]+bias[h][i];
    }
    for(int i=1;i<=hi(h);i++){
       s+=bias[h][i]*o.S[i];
       double cand=f+sqrt((s+p[i]*o.S[i])*exp2(40-h))+exp2(40)*tail[i];
       if(cand<best){best=cand;bestcut=i;}
       unc=min(unc,sqrt((s*exp2(-h)+f*f)*exp2(40))+exp2(40)*tail[i]);
    }
    cout<<o.id<<' '<<setprecision(12)<<-log2(f)<<' '<<-log2(best)<<' '<<-log2(unc)<<' '<<bestcut<<'\n';
  }
}
int main(){
  ios::sync_with_stdio(false);
  for(int i=0;i<=Q;i++)for(int j=0;j<=i;j++)choose[i][j]=j==0?1:choose[i-1][j]+choose[i-1][j-1];
  for(int u=1;u<O;u++)for(int i=0;i<=Q;i++)for(int j=0;j<=i;j++)pm[u][i][j]=choose[i][j]*exp2(-u*j)*pow(1-exp2(-u),i-j);
  for(int h=20;h<=30;h++){
    double mu=33981680.*exp2(-h);
    for(int i=0;i<=Q;i++)bias[h][i]=exp(-mu+i*log(mu)-lgamma(i+1));
  }
  int L,e,m,b;
  while(cin>>L>>e>>m>>b){
     vector<int> c(m),p(m-L);vector<Outer> X(b);
     for(auto &v:c)cin>>v;
     for(auto &v:p)cin>>v;
     for(auto &o:X)cin>>o.id>>o.h>>o.u>>o.r;
     Kernel M(L,e,c,p);
     evaluate(M,X);
     cout.flush();
  }
  return 0;
}
