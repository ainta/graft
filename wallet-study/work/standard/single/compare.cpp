// Workbench comparisons. Includes a snapshot of the independent Astra prototype.
// One deterministic test key per round. No secrets or persistent signing state.
#define GP5_EMBED
#include "trial.hpp"
#include "../../../native/lean.cpp"
#include <algorithm>
namespace study {
using namespace trial;
using Tree=Layers<Point>;
static double us(const Timer& t){return 1e6*t.elapsed();}
static unsigned vecCost(const Nodes& x){return width*x.size();}
struct Slice{
    Nodes row;
    u32 ct;
    Vec sig;
    Slice(const Block& src,int cut):row(src.tree.at(cut)),ct(src.ct),sig(src.ticket){}
    unsigned bytes()const{return vecCost(row)+4+sig.size();}
};
// Retain only a horizontal cut of the middle tree. Recompute a group of
// leaves using the signing key, and the upper Merkle path from public data.
// Never pass a cache-derived root to WOTS.
static Vec useSlice(const Wallet& w,Hash& h,const Part& in,const Slice& s,
                  const Tree& top,unsigned cut){
    const Config& c=w.c;u32 i=in.index>>c.h[0];
    unsigned b=c.h[1],base=(i>>b)<<b,n=1u<<cut;
    check(cut>0 && cut<b && s.row.size()==(1u<<(b-cut)),"slice shape");
    auto start=h.p;
    // Generate complete pairs, including the addressed leaf for the
    // consistency check. The remaining n-1 leaves alone suffice for a path.
    Nodes cur(n);u32 first=(i>>cut)<<cut;
    for(u32 j=0;j<n;j+=2){
        auto a=w.keys(h,slot(1,first+j));cur[j]=a[0];cur[j+1]=a[1];
    }
    Part y=in;
    auto merge=[&](unsigned k){
        y.body.push_back(cur.at(((i>>k)%cur.size())^1));
        for(unsigned j=0;j<cur.size()/2;j++)
            cur[j]=w.parent(h,k+1,(first>>(k+1))+j,cur[2*j],cur[2*j+1],4);
        cur.resize(cur.size()/2);
    };
    for(unsigned k=0;k<cut;k++)merge(k);
    check(cur.size()==1 && cur[0]==s.row.at((i-base)>>cut),"slice consistency");
    cur=s.row;first=base;
    for(unsigned k=cut;k+1<b;k++)merge(k);
    y.body.push_back(cur.at(((i>>(b-1))%2)^1));
    check(h.p-start==u64(n)*(c.leafcost+1)-1+s.row.size()-2,"slice work");
    // The middle path was already appended above.
    return assemble(c,y,Block{{},s.ct,s.sig},top);
}
static void row(int id,int round,int nt,int j,const char* mode,double setup,double latency,
                double total,double verify,u64 sign,u64 prep,u64 cache,unsigned size,unsigned v) {
    std::cout<<std::setprecision(12)<<id<<','<<round<<','<<nt<<','<<j<<','<<mode<<','<<setup<<','<<latency<<','
             <<total<<','<<verify<<','<<sign<<','<<prep<<','<<cache<<','<<size<<','<<v<<'\n';
}
static void graft(const Config& c,int r,int nt,int n,bool full,unsigned cut){
    Wallet s(c),ver(c);auto seed=seq<32>(r);Hash kg;
    Timer start;
    Tree top=s.keygen_local(kg,seed,nt);
    auto pk=s.pk();double setup=us(start);
    std::vector<Block> blocks(1u<<c.h[2]);std::vector<Slice> slices;
    unsigned stores=c.topbytes;
    if(full){
        jobs(blocks.size(),nt,kg,[&](Hash& h,unsigned j){blocks[j]=s.make_block(h,j);});
        setup=us(start);
        for(auto& b:blocks){slices.emplace_back(b,cut);stores+=slices.back().bytes();}
    }
    Vec vectors;
    for(int j=0;j<n;j++){
        auto data=sample_msg(r*10000+j);auto msg=exact<40>(data);
        auto sign=[&](Hash& h,bool reduced){
            auto x=s.sign_inner(h,msg);
            auto i=s.branch(x.index);
            if(!full)return assemble(c,x,s.make_block(h,i,nt),top);
            if(reduced)return useSlice(s,h,x,slices.at(i),top,cut);
            return assemble(c,x,blocks.at(i),top);
        };
        Vec keep;
        Hash h;
        for(int turn=0;turn<=(int)full;turn++){
            bool thin=full && (turn^(j&1));
            Hash hs;
            Timer op;auto sig=sign(hs,thin);double elapsed=us(op);
            double total=us(start);
            if(!turn)keep=sig;
            else check(keep==sig,"cache layout changed signature");
            check(ver.verify_local(h,pk,data,sig,true),"invalid signature");
            Timer v;
            for(int i=0;i<8;i++)check(ver.verify_local(h,pk,data,sig,true),"verify");
            double vt=us(v)/8;
            row(c.p.id,r,nt,j,full?(thin?"slice":"full"):"seed",setup,elapsed,full?-1:total,vt,
                hs.p,kg.p,full?(thin?stores:c.p.cache):0,sig.size(),c.p.verify);
        }
        if(!r && full && j<16){append(vectors,pk);append(vectors,data);append(vectors,keep);}
        if(!r && !j){
            auto root="runs/"+std::to_string(c.p.id);
            if(!full)output(root+"-"+std::to_string(nt)+".vec",keep);
            if(full){
                check(keep==input(root+"-1.vec")&&keep==input(root+"-10.vec"),"seed recovery mismatch");
                auto x=s.sign_inner(h,msg);
                auto b=s.branch(x.index);auto bad=slices.at(b);
                bad.sig[0]^=1;
                check(!ver.verify_local(h,pk,data,useSlice(s,h,x,bad,top,cut),true),"changed cached ticket");
                bad=slices.at(b);
                auto where=((x.index>>c.h[0])>>cut)%bad.row.size();
                bad.row.at(where^1)[5]^=1;
                check(!ver.verify_local(h,pk,data,useSlice(s,h,x,bad,top,cut),true),"changed cached sibling");
            }
        }
    }
    if(!vectors.empty())output("runs/"+std::to_string(c.p.id)+".raw",vectors);
}
static void base(int id,int r,int nt,int n,bool full){
    int height=id==0?10:20;
    auto seed=seq<32>(r);
    lb::Runner signer;paired::SP ver;Hash k;
    Timer start;
    signer.keygen(k,seed,height,nt);
    auto pk=join(signer.P,signer.root);double setup=us(start);
    Vec vectors;
    for(int j=0;j<n;j++){
        auto data=sample_msg(r*10000+j);auto msg=exact<40>(data);Hash h;unsigned extra=0;
        Timer t;
        auto sig=signer.sign_full(h,msg,1,extra);double elapsed=us(t);double total=us(start);
        paired::Record checkme{pk,msg,sig,data};
        u64 count=0;check(ver.run(checkme,true,count)&&count==920,"LS verify");
        Timer v; for(int i=0;i<8;i++)check(ver.run(checkme,true,count),"LS verify");
        double vt=us(v)/8;
        auto memory=cache_bytes(signer.cache)+20*size_t(21-height);
        row(id,r,nt,j,full?"full":"seed",setup,elapsed,full?-1:total,vt,h.p,k.p,full?memory:0,sig.size(),920);
        if(!r&&full&&j<16){append(vectors,pk);append(vectors,data);append(vectors,sig);}
    }
    if(!vectors.empty())output("runs/"+std::to_string(id)+".raw",vectors);
}
} // study
int main(int argc,char** argv){
    try {
        using namespace study;
        check(argc>=5,"compare COLD_ROUNDS WARM_N CUT GRAFT_ID ...");
        int rounds=std::stoi(argv[1]),n=std::stoi(argv[2]),cut=std::stoi(argv[3]);
        std::vector<int> ids={0};
        for(int i=4;i<argc;i++)ids.push_back(std::stoi(argv[i]));
        auto run=[&](int id,int r,int nt,bool full){
            int reps=full?n:1;
            if(id<2){base(id,r,nt,reps,full);return;}
            for(auto& c:choices)if(id==c.p.id){graft(c,r,nt,reps,full,cut);return;}
            throw std::invalid_argument("unknown id");
        };
        std::cout<<"id,round,threads,sample,mode,setup_us,sign_us,first_us,verify_us,sign_count,setup_count,cache,size,verify\n";
        for(int r=0;r<rounds;r++){
            for(int z=0;z<2;z++){
                int nt=(z^(r&1))?10:1;
                for(int id:ids)run(id,r,nt,false);
                std::rotate(ids.begin(),ids.begin()+1,ids.end());
            }
            std::cout<<std::flush;
        }
        if(n){
            for(int id:ids){run(id,0,10,true);std::cout<<std::flush;}
            run(1,0,10,true);std::cout<<std::flush;
        }
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}

