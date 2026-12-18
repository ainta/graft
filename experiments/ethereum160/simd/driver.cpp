// Public test fixtures only. Use the same command loop for both builds.
// The driver sends the full signed record to the controller after timing.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_paired
#include "paired.cpp"
#undef main
#define main unused_lean
#include "lean.cpp"
#undef main
#pragma GCC diagnostic pop
#include "batch.hpp"
namespace test {
using namespace both;
using paired::Record;
constexpr unsigned ids[]={1,72,77};
constexpr unsigned bytes(unsigned id){return id==1?6772:id==72?3799:3819;}
constexpr unsigned vp(unsigned id){return id==1?920:id==72?567:391;}
constexpr unsigned which(unsigned id){return id==1?0:id==72?1:2;}
struct Backend {
    paired::GP wallet{gs::profile(72)},core{gs::profile(77)};
    lb::Runner lean;
    paired::SP verifier;
    std::array<std::vector<Record>,3> fixtures;
    paired::GP& gp(unsigned id){return id==72?wallet:core;}
    paired::Key pub(unsigned id){
        return id==1?join(lean.P,lean.root):gp(id).pk();
    }
    void key(unsigned id,unsigned seed,unsigned threads){
        Hash h;
        auto sk=seq<32>(seed);
        Timer clock;
        if(id==1)lean.keygen(h,sk,10,threads);
        else gp(id).keygen(h,sk,threads);
        auto elapsed=clock.elapsed();
        auto cache=id==1?cache_bytes(lean.cache)+220:cache_bytes(gp(id).cache);
        check(h.p==(id==1?628748:gp(id).p.keygen),"key work");
        check(cache==(id==1?41140:49140),"cache");
        std::cout<<elapsed<<' '<<h.p<<' '<<cache<<' '<<hex(pub(id))<<std::endl;
    }
    bool verify(unsigned id,const Record& r,u64& calls){
        return id==1?verifier.run(r,true,calls):gp(id).run(r,true,calls);
    }
    void sample(unsigned id,unsigned i,unsigned repeat){
        auto m=sample_msg(i);
        auto msg=exact<40>(m);
        auto pk=pub(id);
        Hash h;
        Vec sig;
        unsigned extra=0;
        gs::Stats stats;
        Timer clock;
        if(id==1)sig=lean.sign_full(h,msg,1,extra);
        else sig=gp(id).sign(h,m,{},1,stats);
        double elapsed=clock.elapsed();
        if(id!=1)extra=stats.extra;
        check(pk==pub(id)&&sig.size()==bytes(id),"signature length or key changed");
        Record row{pk,msg,std::move(sig),m};
        u64 used=0;
        Timer verification;
        for(unsigned j=0;j<repeat;j++){
            std::atomic_signal_fence(std::memory_order_seq_cst);
            check(verify(id,row,used),"single signature");
        }
        auto vt=verification.elapsed()/repeat;
        check(used==u64(vp(id))*repeat,"verify work");
        std::cout<<elapsed<<' '<<vt<<' '<<h.p<<' '<<extra<<' '<<vp(id)<<' '
                 <<hex(pk)<<hex(msg)<<hex(row.sig)<<std::endl;
    }
    bool check_group(unsigned id,const Record* rows,bool grouped,u64& cost){
#if FAST_NATIVE
        if(grouped){
            try{
                Hash h;
                for(unsigned i=0;i<16;i+=fast::W){
                    if(id==1?!many::lean(h,rows+i):!many::graft(h,gp(id),rows+i))return false;
                }
                cost+=h.p;return true;
            }catch(const std::invalid_argument&){return false;}
        }
#endif
        for(unsigned i=0;i<16;i++)if(!verify(id,rows[i],cost))return false;
        return true;
    }
    void group(unsigned id,unsigned start,bool grouped){
        check(start<=48,"fixture range");
        auto rows=fixtures[which(id)].data()+start;
        u64 cost=0;
        Timer clock;
        bool ok=check_group(id,rows,grouped,cost);
        double dt=clock.elapsed();
        check(ok && cost==16*vp(id),"16 verification results");
        std::cout<<dt<<' '<<cost<<std::endl;
    }
    void tests(){
        for(unsigned id:ids){
            auto raw=input("fixtures/same-"+std::to_string(id)+".raw");
            auto& rows=fixtures[which(id)];
            rows.clear();
            check(raw.size()==64*(80+bytes(id)),"fixture length");
            for(unsigned j=0;j<64;j++){
                auto p=raw.data()+j*(80+bytes(id));
                rows.push_back({hf::read<40>(p),hf::read<40>(p+40),Vec(p+80,p+80+bytes(id)),Vec(p+40,p+80)});
            }
            for(unsigned start=0;start<64;start+=16)for(bool grouped:{false,true}){
                u64 cost=0;
                check(check_group(id,rows.data()+start,grouped,cost) && cost==16*vp(id),"fixtures");
            }
            for(unsigned j=0;j<16;j++){
                auto reject=[&](){
                    u64 work=0;
                    check(!check_group(id,rows.data(),true,work),"accepted a changed record");
                };
                auto& r=rows[j];
                r.msg[39]^=1;r.m[39]^=1;
                reject();r.msg[39]^=1;r.m[39]^=1;
                r.pk[3]^=2;reject();r.pk[3]^=2;
                r.sig[200+j]^=4;reject();r.sig[200+j]^=4;
                byte last=r.sig.back();r.sig.pop_back();reject();r.sig.push_back(last);
            }
        }
#if FAST_NATIVE
        std::cout<<"ready "<<fast::W<<std::endl;
#else
        std::cout<<"ready "<<(GS_SIMD?2:1)<<std::endl;
#endif
    }
};
}
int main(){
    try{
        test::Backend api;
        std::cout<<std::setprecision(15);
        api.tests();
        std::string op;
        unsigned id,i,n;
        while(std::cin>>op>>id>>i>>n){
            hf::check(id==1||id==72||id==77,"id");
            if(op=="key")api.key(id,i,n);
            else if(op=="sample")api.sample(id,i,n);
            else if(op=="group")api.group(id,i,n);
            else throw std::invalid_argument("command");
        }
    }catch(const std::exception& e){
        std::cerr<<"Check failed: "<<e.what()<<'\n';return 1;
    }
}
