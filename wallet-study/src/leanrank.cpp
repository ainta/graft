// Fast filter using the same state saturation as the bounded Lean recurrence.
// All retained points are independently rechecked in integer arithmetic.
#define MAXD 9
#define JOINT 8
#define main pair_main
#include "pair.cpp"
#undef main
static double masses[8][Q+1][W*W];
static void init_prob() {
    for(int i=0;i<=Q;i++)for(int j=0;j<=i;j++) choose[i][j]=j==0?1:choose[i-1][j]+choose[i-1][j-1];
    for(int u=1;u<=6;u++){
        double b=1./(1<<u);
        pm[u][0][0]=1;
        for(int s=1;s<=Q;s++){
            for(int j=0;j<=9;j++){
                pm[u][s][min(j+1,9)]+=b*pm[u][s-1][j];
                pm[u][s][j]+=(1-b)*pm[u][s-1][j];
            }
        }
        double a[10][10]={};a[0][0]=1;
        for(int s=1;s<=Q;s++){
            double y[10][10]={};
            for(int j=0;j<=9;j++)for(int k=0;k<=9;k++){
                y[j][k]+=(1-2*b)*a[j][k];
                y[min(j+1,9)][k]+=b*a[j][k];
                y[j][min(k+1,9)]+=b*a[j][k];
            }
            for(int j=0;j<=9;j++)for(int k=0;k<=9;k++){
                a[j][k]=y[j][k];
                if(j&&k)masses[u][s][idx(j,k)]+=(1-b)*y[j][k];
            }
            for(int j=1;j<=9;j++)masses[u][s][idx(j,0)]=b*pm[u][s][j];
        }
    }
    for(int h=22;h<=26;h++){
        double mu=33981680.*exp2(-h);
        double c= -floor((33981680.-92)*exp2(6-h))*log(8321./8192.);
        for(int i=0;i<=Q;i++)bias[h][i]=exp(c+i*log(mu)-lgamma(i+1));
    }
}
static inline double young(double a,double b){
    return min(.5*(a+b),min(.125*a+2*b,.125*b+2*a));
}
static inline double dot(const Cell& v,int u,int s){
    double a=0;for(int i=0;i<=9;i++)a+=v[i]*pm[u][s][i];
    return a;
}
static inline double dot(const Row& w,int u,int s){
    double a=0;for(int i=1;i<=9;i++)for(int j=0;j<=i;j++)a+=w[i*W+j]*masses[u][s][i*W+j];
    return a;
}
void calc(const Kernel& M,vector<Outer>& X){
    int maxr=0,minh=30;
    for(auto& x:X){maxr=max(maxr,x.r);minh=min(minh,x.h);}
    vector<vector<Outer*>> fetch(maxr+1);
    for(auto& x:X)fetch[x.r].push_back(&x);
    double a=1./M.t;
    const int end=minh==22?92:minh==23?72:62;
    int jointmax=minh==22?65:minh==23?54:43;
    for(int s=1;s<=end;s++){
        Cell F{};Row P{};F.fill(1);P.fill(1);
        int n=min(8,s);
        for(int r=1;r<=maxr;r++){
            Cell A{};Row B{};
            bool pair=s<=jointmax;
            if(s>8)A[9]=dot(F,M.L,s);
            if(pair&&s>8)
                for(int j=0;j<=9;j++)B[idx(9,0)]+=P[idx(j,0)]*pm[M.L][s][j];
            for(int q=s;q>0;q--){
                if(q<=8){
                    for(int j=1;j<=q;j++)A[q]+=M.A[q][j]*F[j];
                    if(pair)for(int k=0;k<=q/2;k++){
                        int p=idx(q-k,k);double z=0;
                        for(auto [l,x]:M.B[p])z+=x*P[l];
                        B[p]=z;
                    }
                }
                if(q<=1)break;
                for(int j=1;j<=8;j++)F[j]+=a*(F[j+1]-F[j]);
                if(pair){
                    for(int j=1;j<=8;j++){
                        auto b=P.data()+j*W;
                        b[0]+=a*(b[W]-b[0]);
                        for(int k=1;k<j;k++)b[k]+=a*(b[W+k]+b[k+1]-2*b[k]);
                        b[j]+=2*a*(b[W+j]-b[j]);
                    }
                    for(int k=1;k<9;k++)P[9*W+k]+=a*(P[9*W+k+1]-P[9*W+k]);
                }
            }
            if(pair&&s>8)for(int j=1;j<=9;j++)for(int k=max(1,9-j);k<=j;k++)B[idx(j,k)]=young(B[idx(j,0)],B[idx(k,0)]);
            F=A;P=B;
            for(auto o:fetch[r]){
                o->F[s]=dot(F,o->u,s);if(pair)o->S[s]=dot(P,o->u,s);
            }
        }
    }
    for(auto& o:X){
        double f=0,best=1,Z=0,tail[Q+1]{};int l=0;
        for(int i=end;i>0;i--){f+=bias[o.h][i]*o.F[i];tail[i-1]=f;}
        for(int i=1;i<=jointmax;i++){
            Z+=bias[o.h][i]*o.S[i];
            double y=sqrt((Z*exp2(-o.h)+f*f)*exp2(40))+exp2(40)*tail[i];
            if(y<best){best=y;l=i;}
        }
        cout<<o.id<<' '<<setprecision(12)<<-log2(f)<<' '<<-log2(best)<<' '<<-log2(best)<<' '<<l<<'\n';
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);init_prob();
    int L,e,m,b;
    while(cin>>L>>e>>m>>b){
        vector<int> c(m),p(m-L);vector<Outer>X(b);
        for(int&v:c)cin>>v;
        for(int&v:p)cin>>v;
        for(auto&x:X)cin>>x.id>>x.h>>x.u>>x.r;
        Kernel M(L,e,c,p);
        calc(M,X);
    }
}
