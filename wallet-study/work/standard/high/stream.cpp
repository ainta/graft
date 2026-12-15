// Independent cache provisioning check using public test seeds only.
// Only one temporary intermediate tree per worker is live.
#include "trial.hpp"
namespace stream {
using namespace trial;
using Tree=Layers<Point>;
#include "transport.hpp"
struct Prepared {Key pk;Vec store;};
Prepared provision(const Config& c,Hash& h,const B32& seed,unsigned nt){
    Wallet s(c);
    auto top=s.keygen_local(h,seed,nt);
    unsigned cut=c.h[1]-5,count=1u<<c.h[2];
    unsigned step=4+(bits*c.p.w.size()+7)/8+32*width;
    Vec store;
    store.reserve(c.topbytes+step*count);
    for(auto& row:top)for(auto& z:row)append(store,z);
    check(store.size()==c.topbytes,"public directory");
    store.resize(c.topbytes+step*count);
    jobs(count,nt,h,[&](Hash& g,unsigned j){
        const auto b=s.make_block(g,j,1);
        Vec out;
        append(out,be32(b.ct));append(out,b.ticket);
        for(auto& v:b.tree.at(cut))append(out,v);
        check(out.size()==step,"cache segment");
        std::copy(out.begin(),out.end(),store.begin()+c.topbytes+j*step);
    });
    return {s.pk(),std::move(store)};
}
void run(const Config& c,unsigned nt,unsigned trial){
    auto seed=seq<32>(0);
    unsigned cut=c.h[1]-5;
    Hash h;
    Timer t;auto z=provision(c,h,seed,nt);double seconds=t.elapsed();
    const std::string file="runs/"+std::to_string(c.p.id);
    auto answers=input(file+".raw");
    Wallet check_sig(c);
    for(unsigned j=0;j<16;j++){
        auto msg=sample_msg(j);
        auto p=Device::send(c,h,seed,exact<40>(msg),cut);
        auto sig=Host::finish(c,h,z.pk,exact<40>(msg),p,z.store,cut);
        check(check_sig.verify_local(h,z.pk,msg,sig,true),"streamed signature verification");
        check(std::equal(sig.begin(),sig.end(),answers.begin()+80+(80+c.p.wire)*j),"streamed vector");
    }
    std::cout<<c.p.id<<","<<trial<<","<<nt<<","<<z.store.size()<<","<<std::setprecision(10)<<seconds<<","<<hex(Hash{}.h(z.store))<<std::endl;
}
}
int main(int argc,char** argv){
    using namespace stream;
    check(argc>=4,"stream THREADS REPEATS ID ...");
    unsigned nt=std::stoi(argv[1]),reps=std::stoi(argv[2]);
    std::cout<<"id,round,workers,stored_bytes,seconds,keccak256\n";
    for(unsigned r=0;r<reps;r++){
        for(int j=0;j<argc-3;j++){
            int id=std::stoi(argv[3+(j+r)%(argc-3)]);
            auto p=std::find_if(choices.begin(),choices.end(),[&](const Config& z){return z.p.id==id;});
            check(p!=choices.end(),"unknown id");run(*p,nt,r);
        }
    }
}

