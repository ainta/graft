#include <map>
// Side-by-side measurements using the same compiler and Keccak kernels.
// Only public sequential seeds and fixed 40-byte messages are used.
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
namespace experiment {
using namespace trial;
const Config& conf(unsigned id){
    for(auto& c:choices)if(unsigned(c.p.id)==id)return c;
    throw std::invalid_argument("profile");
}
struct Candidate {
    Wallet signer,checker; Layers<Point> top; std::vector<Block> tab;
    explicit Candidate(const Config& c):signer(c),checker(c),tab(1u<<c.h[2]){}
};
struct Measurements {
    B32 seed{};
    unsigned k,nt,samples;
    std::array<lb::Runner,2> lean;
    paired::SP leancheck;
#ifdef HIGH_SERIES
#ifdef FIXED_SERIES
    std::vector<unsigned> ids{0,1,225,228,229,230,231,232,233,234,235};
#elif defined(LOW_SERIES)
    std::vector<unsigned> ids{0,1,212,220,221,222,223,224,225,226,227};
#elif defined(DUAL_SERIES)
    std::vector<unsigned> ids{0,1,204,212,213,214,215,216,217,218,219};
#else
    std::vector<unsigned> ids{0,1,204,205,206,208,209};
#endif
    std::map<unsigned,std::ofstream> streams;
#else
    std::vector<unsigned> ids{0,1,196,197,198,202};
#endif
    std::map<unsigned,std::unique_ptr<Candidate>> pool;
    std::mt19937 rng;
    Measurements(unsigned offset,unsigned threads,unsigned count):
        seed(seq<32>(offset)),k(offset),nt(threads),samples(count),rng(offset+17891){}
    void setup(unsigned id) {
        Hash h,q; double kg=0,fill=0;
        if(id<2){
            Timer t;
            lean[id].keygen(h,seed,id?10:20,nt);
            kg=t.elapsed();
            check(h.p==(id?628748ull:643825664ull),"reference cost");
        } else {
            const auto& c=conf(id);
#ifdef HIGH_SERIES
            auto stem=std::string("build/")+std::to_string(id)+(k?"-"+std::to_string(k):"");
#ifdef FIXED_SERIES
            if(id==225)stem+="-fixed";
#elif defined(LOW_SERIES)
            if(id==212)stem+="-low";
#elif defined(DUAL_SERIES)
            if(id==204)stem+="-dual";
#endif
            streams[id].open(stem+".raw",std::ios::binary);
            check(bool(streams[id]),"open vector file");
#endif
            pool[id]=std::make_unique<Candidate>(c); auto& x=*pool[id];
            Timer t;
            x.top=x.signer.keygen_local(h,seed,nt);kg=t.elapsed();
            Timer pre;
            jobs(x.tab.size(),nt,q,[&](Hash& g,unsigned j){x.tab[j]=x.signer.make_block(g,j);});
            fill=pre.elapsed();
        }
        std::cout<<"setup,"<<k<<","<<id<<","<<h.p<<","<<kg<<","<<q.p<<","<<fill<<std::endl;
    }
    void process(unsigned id,unsigned index){
        auto m=sample_msg(index); Message msg=exact<40>(m);
        Hash h,g;
        unsigned extra=0;
        Vec sig;Key pk;unsigned expected;
        double sign,verify;
        constexpr int R=16;
        if(id<2){
            Timer t;
            sig=lean[id].sign_full(h,msg,1,extra);
            sign=t.elapsed();pk=join(lean[id].P,lean[id].root);
            paired::Record item{pk,msg,sig,m};
            Timer v;
            for(int j=0;j<R;j++)check(leancheck.run(item,true,g.p),"reference verification");
            verify=v.elapsed()/R;expected=920;
        } else {
            auto& x=*pool[id];
            auto& s=x.signer;
            Timer t;
            auto part=Wallet::seed_part(s.c,h,seed,msg);
            sig=assemble(s.c,part,x.tab[s.branch(part.index)],x.top);
            sign=t.elapsed();
            pk=s.pk();
            Timer v;
            for(int j=0;j<R;j++)check(x.checker.verify_local(g,pk,m,sig,true),"candidate verification");
            verify=v.elapsed()/R;expected=s.p.verify;
        }
        check(g.p==u64(R)*expected,"verify work");
#ifdef HIGH_SERIES
        if(id>=204){
            auto& out=streams.at(id);
            out.write(reinterpret_cast<const char*>(pk.data()),40);
            out.write(reinterpret_cast<const char*>(msg.data()),40);
            out.write(reinterpret_cast<const char*>(sig.data()),sig.size());
            check(bool(out),"write vector file");
        }
#endif
        std::cout<<"sample,"<<k<<","<<id<<","<<index<<","<<h.p<<","<<sign<<","<<verify<<","<<sig.size()<<","<<expected<<"\n";
    }
    void cold(unsigned id,unsigned i,unsigned ntree){
        Message m=exact<40>(sample_msg(i));
        Hash h; Vec sig;Key pk;
        double elapsed,kg;
        if(id==0)return;
        if(id==1){
            lb::Runner cold;
            unsigned extra=0;
            Timer t;
            cold.keygen(h,seed,10,ntree);kg=t.elapsed();
            sig=cold.sign_full(h,m,1,extra);
            elapsed=t.elapsed();
            pk=join(cold.P,cold.root);
            check(pk==join(lean[id].P,lean[id].root),"reference restore");
            Hash g;
            check(leancheck.run({pk,m,sig,sample_msg(i)},true,g.p),"reference cold verify");
        } else {
            auto& x=*pool[id];auto& c=x.signer.c;
            Wallet restored(c);
            Timer t;
            auto tree=restored.keygen_local(h,seed,ntree);kg=t.elapsed();
            auto a=restored.sign_inner(h,m);
            auto b=restored.make_block(h,restored.branch(a.index),ntree);
            sig=assemble(c,a,b,tree);
            elapsed=t.elapsed();pk=restored.pk();
            Hash g;
            check(pk==x.signer.pk()&&x.checker.verify_local(g,pk,sample_msg(i),sig,true),"cold verify");
            auto part=Wallet::seed_part(c,g,seed,m);
            check(sig==assemble(c,part,x.tab[x.signer.branch(part.index)],x.top),"warm/cold bytes");
        }
        std::cout<<"cold,"<<k<<","<<id<<","<<i<<","<<ntree<<","<<h.p<<","<<kg<<","<<elapsed<<"\n";
    }
    void run(){
        std::shuffle(ids.begin(),ids.end(),rng);
        for(unsigned id:ids)setup(id);
        for(unsigned i=0;i<samples;i++){
            std::shuffle(ids.begin(),ids.end(),rng);
            for(unsigned id:ids)process(id,i);
        }
        for(unsigned i=0;i<12;i++){
            std::shuffle(ids.begin(),ids.end(),rng);
            for(unsigned id:ids){
                if((i+id)%2){cold(id,i,1);cold(id,i,nt);}
                else{cold(id,i,nt);cold(id,i,1);}
            }
        }
        std::cout<<"done,"<<k<<","<<samples<<std::endl;
    }
};
}
int main(int argc,char** argv) {
    try{
        hf::check(argc==4,"compare offset threads samples");
        std::cout<<std::setprecision(12);
        experiment::Measurements m(std::stoul(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]));
        m.run();return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
