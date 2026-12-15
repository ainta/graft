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
#include "transport.hpp"
static void row(int id,int round,int nt,int j,const char* mode,double setup,double latency,
                double total,double verify,u64 sign,u64 prep,u64 cache,unsigned size,unsigned v) {
    std::cout<<std::setprecision(12)<<id<<','<<round<<','<<nt<<','<<j<<','<<mode<<','<<setup<<','<<latency<<','
             <<total<<','<<verify<<','<<sign<<','<<prep<<','<<cache<<','<<size<<','<<v<<'\n';
}
static void graft(const Config& c,int r,int nt,int n,bool full){
    Wallet s(c),ver(c);auto seed=seq<32>(r);Hash kg;
    Timer start;
    Tree top=s.keygen_local(kg,seed,nt);
    auto pk=s.pk();double setup=us(start);
    std::vector<Block> blocks(1u<<c.h[2]);Vec store;unsigned cut=c.h[1]-5;
    unsigned stores=c.topbytes;
    if(full){
        jobs(blocks.size(),nt,kg,[&](Hash& h,unsigned j){blocks[j]=s.make_block(h,j);});
        store=Host::store(c,top,blocks,cut);stores=store.size();
        setup=us(start);
    }
    Vec vectors;
    for(int j=0;j<n;j++){
        auto data=sample_msg(r*10000+j);auto msg=exact<40>(data);
        auto sign=[&](Hash& h,bool reduced){
            if(reduced){
                auto packet=Device::send(c,h,seed,msg,cut);
                return Host::finish(c,h,pk,msg,packet,store,cut);
            }
            auto x=full?Wallet::seed_part(c,h,seed,msg):s.sign_inner(h,msg);
            auto i=s.branch(x.index);
            if(!full)return assemble(c,x,s.make_block(h,i,nt),top);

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
                auto packet=Device::send(c,h,seed,msg,cut);
                Vec witness;
                check(Host::finish(c,h,pk,msg,packet,store,cut,&witness)==keep,"transport");
                output(root+".part",packet);output(root+".proof",witness);
                auto x=Wallet::seed_part(c,h,seed,msg);
                auto b=s.branch(x.index);
                unsigned tagBytes=(c.p.w.size()*bits+7)/8;
                unsigned base=c.topbytes+b*(4+tagBytes+32*width);
                unsigned loc=((x.index>>(c.h[0]+cut))%32)^1;
                for(unsigned pos:{base, base+4,base+4+tagBytes+width*loc, width*(b^1)}){
                    store.at(pos)^=1;
                    check(!ver.verify_local(h,pk,data,Host::finish(c,h,pk,msg,packet,store,cut),true),"modified public path");
                    store.at(pos)^=1;
                }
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
        check(argc>=4,"compare COLD_ROUNDS WARM_N GRAFT_ID ...");
        int rounds=std::stoi(argv[1]),n=std::stoi(argv[2]);
        std::vector<int> ids={0};
        for(int i=3;i<argc;i++)ids.push_back(std::stoi(argv[i]));
        auto run=[&](int id,int r,int nt,bool full){
            int reps=full?n:1;
            if(id<2){base(id,r,nt,reps,full);return;}
            for(auto& c:choices)if(id==c.p.id){graft(c,r,nt,reps,full);return;}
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

