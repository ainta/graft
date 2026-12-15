// One executable, interleaving the Standard profile and cache sizes on the
// same public seeds and messages. All final signatures compared with fixtures.
#define WALLET_AS_LIBRARY
#include "../../astra-standard/wallet.cpp"
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#endif
#define main unused_reference_runner
#include "../../../native/lean.cpp"
#undef main
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#include <map>
namespace compare_cache {
using namespace trial;
using Tree=Layers<Point>;
#include "../high/transport.hpp"
struct Entry{
    const Config& c; Wallet signer,verify; Tree top; std::vector<Block> blocks; std::map<unsigned,Vec> stores; Key pk; Vec records;
    Entry(const Config& conf,const B32& seed,unsigned offset,unsigned workers): c(conf),signer(c),verify(c),blocks(1u<<c.h[2]) {
        Hash h;
        top=signer.keygen_local(h,seed,workers);pk=signer.pk();
        jobs(blocks.size(),workers,h,[&](Hash& x,unsigned j){blocks[j]=signer.make_block(x,j);});
        for(unsigned row:{16,32,64})
            stores.emplace(row,Host::store(c,top,blocks,c.h[1]-(row==16?4:row==32?5:6)));
        records=input("../../astra-standard/build/"+std::to_string(c.p.id)+(offset?"-"+std::to_string(offset):"")+".raw");
        check(records.size()==80*(80+c.p.wire),"expected 80 messages per seed");
    }
};
void run(unsigned offset,int n){
    B32 seed=seq<32>(offset);
    std::mt19937 draw(28687+offset);
    Hash h;
    lb::Runner ls;paired::SP checker;
    ls.keygen(h,seed,10,8);
    const auto key=join(ls.P,ls.root);
    std::map<unsigned,std::unique_ptr<Entry>> pool;
    std::vector<std::pair<unsigned,unsigned>> order{{1,0}};
    for(auto& c:choices){
        if(c.p.id!=216&&c.p.id!=220&&c.p.id!=225)continue;
        pool[c.p.id]=std::make_unique<Entry>(c,seed,offset,8);
        for(unsigned row:{0,16,32,64})order.emplace_back(c.p.id,row);
    }
    check(pool.size()==3,"missing candidate");
    for(int sample=0;sample<n;sample++){
        auto data=sample_msg(sample);
        Message msg=exact<40>(data);
        std::shuffle(order.begin(),order.end(),draw);
        for(auto [id,row]:order){
            Hash g,v; Vec sig;unsigned stored=0;
            double ms,us;
            constexpr int Reps=4;
            if(id==1){
                unsigned extra=0;
                Timer t;sig=ls.sign_full(g,msg,1,extra);ms=t.elapsed()*1000;
                paired::Record item{key,msg,sig,data};
                Timer q;for(int j=0;j<Reps;j++)check(checker.run(item,true,v.p),"Standard");
                us=q.elapsed()*1e6/Reps;
                stored=cache_bytes(ls.cache)+20*11;
                check(stored==41140 && v.p==Reps*920 && sig.size()==6772,"reference costs");
            }else{
                auto& x=*pool.at(id);
                const auto& c=x.c;
                if(!row){
                    Timer t;auto p=Wallet::seed_part(c,g,seed,msg);
                    sig=assemble(c,p,x.blocks[x.signer.branch(p.index)],x.top);ms=t.elapsed()*1000;
                    stored=c.p.cache;
                }else{
                    const auto& store=x.stores.at(row);
                    unsigned cut=c.h[1]-(row==16?4:row==32?5:6);
                    Timer t;auto p=Device::send(c,g,seed,msg,cut);
                    sig=Host::finish(c,g,x.pk,msg,p,store,cut);ms=t.elapsed()*1000;
                    stored=store.size();
                }
                Timer q;for(int j=0;j<Reps;j++)check(x.verify.verify_local(v,x.pk,data,sig,true),"GRAFT");
                us=q.elapsed()*1e6/Reps;
                check(v.p==Reps*c.p.verify&&sig.size()==c.p.wire,"profile costs");
                auto ref=x.records.begin()+sample*(80+c.p.wire);
                check(std::equal(x.pk.begin(),x.pk.end(),ref)&&std::equal(msg.begin(),msg.end(),ref+40)&&
                      std::equal(sig.begin(),sig.end(),ref+80),"changed signature");
            }
            std::cout<<offset<<','<<sample<<','<<id<<','<<row<<','<<stored<<','<<sig.size()<<','<<g.p<<','<<ms<<','<<us<<'\n';
        }
    }
    std::cout<<std::flush;
}
}
int main(int argc,char**argv){
    int n=argc>1?std::stoi(argv[1]):80;
    if(n<1||n>80)return 1;
    std::cout<<std::setprecision(12)<<"seed,message,id,slice_width,cache_bytes,bytes,permutations,sign_ms,verify_us\n";
    for(unsigned offset:{0,37,93})compare_cache::run(offset,n);
}
