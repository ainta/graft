#define main pair_stage
#include "pair.cpp"
#undef main
// Fast first moment and necessary Jensen screen on a range of designs.
// Only for ranking. No approximations are used to certify a selected row.
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  for(int i=0;i<=Q;i++)for(int j=0;j<=i;j++)choose[i][j]=j==0?1:choose[i-1][j]+choose[i-1][j-1];
  for(int u=1;u<O;u++)for(int i=0;i<=Q;i++)for(int j=0;j<=i;j++)pm[u][i][j]=choose[i][j]*exp2(-u*j)*pow(1-exp2(-u),i-j);
  for(int h=20;h<=30;h++){
    double mu=33981680.*exp2(-h);
    for(int i=0;i<=Q;i++)bias[h][i]=exp(-mu+i*log(mu)-lgamma(i+1));
  }
  int L,gg,sk,v,m,n,e,t;
  long long tested=0,retained=0;
  for(int z=0;cin>>L>>gg>>sk>>v>>m>>n>>e;z++){
    vector<int> c(m),pos(m-L);for(auto &i:c)cin>>i;for(auto &i:pos)cin>>i;
    double density=log2(n)+L;t=1<<L;
    int r0=max(1,int(138/density)),R=min({int(232/density),int(161/m),int(610/v)});
    if(R<r0)continue;
    Kernel M(L,e,c,pos);assert(n==M.N);
    double mat[Q+1][K+1][K+1]{},vec[Q+1][K+1]{};
    const int cutoff=69;
    for(int q=1;q<=cutoff;q++)for(int i=1;i<=min(K,q);i++){
      vec[q][i]=1;
      for(int j=1;j<=i;j++)for(int k=j;k<=min(K,q);k++)mat[q][i][k]+=M.A[i][j]*pm[L][q-i][k-j];
    }
    for(int r=1;r<=R;r++){
      double ag[8][Q+1]{};
      for(int q=1;q<=cutoff;q++){
        double y[K+1]{};
        for(int i=1;i<=K;i++)for(int k=1;k<=K;k++)y[i]+=mat[q][i][k]*vec[q][k];
        for(int i=1;i<=K;i++)vec[q][i]=y[i];
        if(r>=r0)for(int u=2;u<=6;u++)for(int i=1;i<=K;i++)ag[u][q]+=pm[u][q][i]*y[i];
      }
      if(r<r0)continue;
      for(int u=2;u<=6;u++){
         int count=(1<<u)+t*(r-1);
         int G=count*gg+(count*sk*21+135)/136+(1<<u)-1;
         int h0=22;
         for(int h=h0;h<=25;h++){
             tested++;
             if(u+h<25)continue;
             int b=std::max(0,h-23);
             int labels=h+u+r*m,V=h+u+r*v+1;
             double d=h+u+density*r;
             if(d>=256 || labels>=174 || (G<<b)>1900000)break;
             double mean=0;
             for(int q=1;q<=cutoff;q++)mean+=ag[u][q]*bias[h][q];
             double su=-log2(mean);
             if(su<139||su>197)continue;
             double best=1e10,tail=0,sq=0,S[Q+1]{};
             for(int q=1;q<=cutoff;q++){sq+=ag[u][q]*ag[u][q]*bias[h][q];S[q]=sq;}
             for(int q=cutoff;q>=1;q--){
                best=min(best,sqrt((S[q]*exp2(-h)+mean*mean)*exp2(40))+tail*exp2(40));
                tail+=ag[u][q]*bias[h][q];
             }
             double approx=-log2(best);
             double trials=max({1.,exp2(159.1-su),exp2(144-approx)});
             if(trials>exp2(256-d))continue;
             double score=(G<<b)+trials;
             bool ok=(labels<=128&&V<=307&&score<520000)
                  || (labels<=152&&V<=417&&score<128000)
                  || (labels<=156&&V<=322&&score<128000)
                  || (labels<=167&&V<=219&&score<180000)
                  || (labels<=138&&V<=331&&score<182000)
                  || (labels<=119&&V<=318&&score<610000)
                  || (labels<=114&&V<=486&&score<780000)
                  || (labels<=140&&V<=245&&score<640000);
             if(!ok)continue;
             retained++;
             cout<<h<<' '<<L<<' '<<u<<' '<<r<<' '<<z<<' '<<V<<' '<<labels<<' '<<G<<' '<<setprecision(9)<<d<<' '<<su<<' '<<trials<<'\n';
         }
      }
    }
  }
  cerr<<"Visited "<<tested<<", retained "<<retained<<'\n';
}
