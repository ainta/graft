// Wallet workloads measured in one process. Every secret is a public fixture.
// Compressed public leaves are decoded and hashed on the helper without a seed.
#define WALLET_AS_LIBRARY
#include "wallet.cpp"
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#endif
#define main unused_reference_runner
#include "../../native/lean.cpp"
#undef main
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
namespace usecase {
using namespace trial;
struct Compact{Vec leaves,proof;u32 ct;};
Layers<Point> rebuild(const Wallet& pub,Hash& h,int layer,u32 first,const Vec& blob){
    auto height=pub.c.h[layer];
    unsigned n=1u<<height;
    Layers<Point> tree(height);
    tree[0]=unpack(blob,n);
    for(int i=1;i<height;i++){
        n>>=1;
        tree[i].resize(n);
        for(unsigned k=0;k<n;k++)
            tree[i][k]=pub.parent(h,i,(first>>i)+k,tree[i-1][2*k],tree[i-1][2*k+1],3+layer);
    }
    return tree;
}
Vec from_leaves(const Wallet& pub,Hash& h,const Part& part,const Vec& top,const Compact& data){
    auto base=h.p;
    check(pub.seed==B32{},"helper must never receive the seed");
    auto t=rebuild(pub,h,2,0,top);
    Block b;b.ticket=data.proof;b.ct=data.ct;
    b.tree=rebuild(pub,h,1,pub.branch(part.index)<<pub.c.h[1],data.leaves);
    check(h.p-base==(1u<<pub.c.h[1])+(1u<<pub.c.h[2])-4,"public path work");
    return assemble(pub.c,part,b,t);
}
const Config& select(unsigned id) {
    for(auto& c:choices)if(unsigned(c.p.id)==id)return c;
    throw std::invalid_argument("profile");
}
struct Experiment {
    const unsigned nt=8;
    const unsigned iterations=16;
    unsigned offset;
    B32 seed;
    std::mt19937 random;
    lb::Runner lean;
    paired::SP leancheck;
    paired::GP g71,g72,g77;
    Wallet s,v,pub;
    Key key;
    Layers<Point> top;
    std::vector<Block> blocks;
    Vec top2;
    std::vector<Compact> tiny;
    Experiment(unsigned index):offset(index),seed(seq<32>(index)),random(81328+index),
         g71(profile(71)),g72(profile(72)),g77(profile(77)),s(select(225)),v(s.c),pub(s.c){}
    paired::GP& original(unsigned id){return id==71?g71:id==72?g72:g77;}
    void setup(int id){
        Hash h,p; Timer t;double kg,fill=0;size_t bytes=0;
        if(id==1){
            lean.keygen(h,seed,10,nt);kg=t.elapsed();
            check(h.p==628748,"lean key cost");
            bytes=cache_bytes(lean.cache)+220;
        }else if(id<100){
            auto& g=original(id);
            g.keygen(h,seed,nt);kg=t.elapsed();bytes=cache_bytes(g.cache);
            check(h.p==g.p.keygen && bytes==g.p.cache,"GRAFT setup");
        }else{
            top=s.keygen_local(h,seed,nt);kg=t.elapsed();
            bytes=s.c.p.cache;key=s.pk();pub.P=s.P;
            Timer f;
            blocks.resize(1u<<s.c.h[2]);
            jobs(blocks.size(),nt,p,[&](Hash& g,unsigned j){blocks[j]=s.make_block(g,j);});
            fill=f.elapsed();
            top2=pack(top[0]);tiny.resize(blocks.size());size_t compressed=top2.size();
            for(unsigned j=0;j<blocks.size();j++){
                tiny[j]={pack(blocks[j].tree[0]),blocks[j].ticket,blocks[j].ct};
                compressed+=tiny[j].leaves.size()+tiny[j].proof.size()+4;
            }
            check(compressed==5829248,"compact bytes");
        }
        std::cout<<"setup,"<<offset<<","<<id<<","<<kg<<","<<h.p<<","<<fill<<","<<p.p<<","<<bytes<<std::endl;
    }
    // Only profile 225 varies its public cache at run time. "leaf" uses
    // compressed leaf rows. "top1" and "top8" generate the selected block.
    void sample(int id,unsigned i,const std::string& mode){
        auto m=sample_msg(i);auto msg=exact<40>(m);Hash h,g;Vec sig;
        unsigned expected=0;double dt=0,vt=0;Key pk;
        bool cold=mode=="cold1"||mode=="cold8";
        unsigned nthreads=mode=="cold1"?1:nt;
        if(id==1){
            lb::Runner restored;
            auto& signer=cold?restored:lean;
            unsigned extra=0;Timer t;
            if(cold)signer.keygen(h,seed,10,nthreads);
            sig=signer.sign_full(h,msg,1,extra);dt=t.elapsed();
            pk=join(signer.P,signer.root);
            check(pk==join(lean.P,lean.root),"lean restoration");
            paired::Record row{pk,msg,sig,m};
            Timer q;
            for(unsigned j=0;j<iterations;j++)check(leancheck.run(row,true,g.p),"lean verification");
            vt=q.elapsed()/iterations;expected=920;
        }else if(id<100){
            auto& baseline=original(id);
            paired::GP restored(baseline.p);
            auto& signer=cold?restored:baseline;Stats info;Timer t;
            if(cold)signer.keygen(h,seed,nthreads);
            sig=signer.sign(h,m,{},1,info);dt=t.elapsed();
            pk=signer.pk();check(pk==baseline.pk(),"GRAFT restoration");
            paired::Record row{pk,msg,sig,m};
            Timer q;
            for(unsigned j=0;j<iterations;j++)check(baseline.paired(g,row),"GRAFT verification");
            vt=q.elapsed()/iterations;expected=baseline.p.verify;
        }else{
            Wallet restored(s.c); Timer t;
            if(cold){
                auto rows=restored.keygen_local(h,seed,nthreads);
                auto part=restored.sign_inner(h,msg);
                auto b=restored.make_block(h,restored.branch(part.index),nthreads);
                sig=assemble(s.c,part,b,rows);
                check(key==restored.pk(),"225 restoration");
            }else{
                auto part=Wallet::seed_part(s.c,h,seed,msg);
                auto j=s.branch(part.index);
                if(mode=="leaf")sig=from_leaves(pub,h,part,top2,tiny[j]);
                else if(mode=="top1"||mode=="top8"){
                    auto b=s.make_block(h,j,mode=="top1"?1:nt);
                    sig=assemble(s.c,part,b,top);
                }else sig=assemble(s.c,part,blocks[j],top);
            }
            dt=t.elapsed();
            if(mode!="full"){
                Hash tmp;auto part=Wallet::seed_part(s.c,tmp,seed,msg);
                check(sig==assemble(s.c,part,blocks[s.branch(part.index)],top),"byte equality");
            }
            Timer q;
            for(unsigned j=0;j<iterations;j++)check(v.verify_local(g,key,m,sig,true),"225 verification");
            vt=q.elapsed()/iterations;expected=s.c.p.verify;
        }
        check(g.p==u64(expected)*iterations,"verification work");
        std::cout<<"sample,"<<offset<<","<<id<<","<<mode<<","<<i<<","<<dt<<","<<h.p<<","<<vt<<","<<expected<<","<<sig.size()<<"\n";
    }
    void run(){
        std::vector<int> ids{1,71,72,77,225};
        std::shuffle(ids.begin(),ids.end(),random);
        for(auto id:ids)setup(id);
        for(int j=0;j<80;j++){
            std::shuffle(ids.begin(),ids.end(),random);
            for(auto id:ids)sample(id,j,"full");
        }
        for(int j=0;j<32;j++){
            std::vector<std::string> states{"full","leaf","top1","top8"};
            std::shuffle(states.begin(),states.end(),random);
            for(auto& mode:states)sample(225,j+80,mode);
        }
        for(int j=0;j<2;j++){
            std::shuffle(ids.begin(),ids.end(),random);
            for(auto id:ids){sample(id,j,"cold1");sample(id,j,"cold8");}
        }
        std::cout<<"done,"<<offset<<std::endl;
    }
};
}
int main(){
    try{
        std::cout<<std::setprecision(12);
        for(unsigned i:{0,37,93})usecase::Experiment(i).run();
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
