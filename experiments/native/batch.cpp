#include <memory>
// Generate matched raw inputs. Only public fixture seeds, never deployed keys.
#include "../../reference/ethereum/gs.hpp"
#define main aux_lean_main
#include "lean.cpp"
#undef main
using namespace both;

int main(int argc,char** argv) {
    try {
        check(argc==6,"batch ID keys per_key threads file");
        unsigned id=std::stoul(argv[1]), nk=std::stoul(argv[2]), per=std::stoul(argv[3]), nt=std::stoul(argv[4]);
        std::ofstream raw(argv[5],std::ios::binary);
        std::ofstream frame(std::string(argv[5])+".frame",std::ios::binary);
        check(raw.good()&&frame.good(),"open batch");
        for (unsigned k=0;k<nk;++k) {
            auto seed=seq<32>(0);
            big32(seed.data()+24,k+30311);
            Hash h;
            Timer start;
            lb::Runner lean;
            std::unique_ptr<gs::Scheme> graft;
            if (id) {
                graft=std::make_unique<gs::Scheme>(gs::profile(id));
                graft->keygen(h,seed,nt);
            } else lean.keygen(h,seed,18,nt);
            auto pk=id?graft->pk():join(lean.P,lean.root);
            double kt=start.elapsed();
            for (unsigned t=0;t<per;++t) {
                auto msg=seq<36>(0);
                msg.fill(0xc5);
                u64 it=uint64_t(t)*nk+k;
                for(int j=0;j<8;++j)msg[j]=byte(it>>(8*j));
                for(int enc=0;enc<2;enc++) {
                auto& f=enc?frame:raw;
                if(enc)for(unsigned j=32;j<36;++j)msg[j]=0;
                Vec sig; unsigned extra=0;
                if (id) {
                    gs::Stats stats;
                    Vec m(msg.begin(),msg.end());
                    sig=graft->sign(h,m,{},nt,stats);
                    check(graft->verify(h,pk,m,{},sig),"graft verify");
                } else {
                    sig=lean.sign_full(h,msg,nt,extra);
                    check(lean.verify(msg,sig),"lean verify");
                }
                auto emit=[&](const auto& v){ f.write(reinterpret_cast<const char*>(v.data()),v.size()); };
                f.seekp(std::streamoff(it)*(72+sig.size()));
                emit(pk);emit(msg);emit(sig);
                check(f.good(),"write batch");
                }
            }
            std::cout<<id<<" "<<k<<" "<<per<<" "<<kt<<" "<<start.elapsed()<<std::endl;
        }
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}

