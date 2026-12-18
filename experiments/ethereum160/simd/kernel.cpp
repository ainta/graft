// Fixed public states, test each variant against the portable algorithm
// before measuring. Each trial feeds the output of a round into the next.
#include "wallet-study/code/sponge.hpp"
#include <chrono>
#include <random>
#include <iostream>
#include <iomanip>
using namespace hf;
using fptr=void(*)(void*,const u64*);
extern "C" void graft_scalar(void*,const u64*);
#define MODE(n) extern "C" void graft_pair_ ## n(void*,const u64*);
MODE(0) MODE(1) MODE(4) MODE(5) MODE(7) MODE(8) MODE(12) MODE(16) MODE(20)
#define MIXED(n) \
extern "C" void graft_mixed_ ## n(void*,void*); \
extern "C" void graft_stride_ ## n(void*,const u64*); \
void mixed_ ## n(void* array,const u64* k){ \
    u64* p=static_cast<u64*>(array); \
    graft_mixed_ ## n(p,p+6);graft_mixed_ ## n(p+2,p+7);graft_stride_ ## n(p+4,k); \
}
MIXED(0) MIXED(4) MIXED(5) MIXED(7) MIXED(12) MIXED(20)
#define H(n) Kernel{100+n,8,mixed_ ## n}
struct Kernel{int id;unsigned lanes;fptr run;};
#define M(n) Kernel{n,2,graft_pair_ ## n}
__attribute__((noinline)) void original_one(void* s,const u64*){permute_ref((u64*)s);}
__attribute__((noinline)) void original_pair(void* s,const u64*){fast::keccak_arm(s,1);}
int main(){
    std::mt19937_64 rng(162);
    Kernel kernels[]={{-1,1,original_one},{-2,1,graft_scalar},{-3,2,original_pair},
                      M(0),M(1),M(4),M(5),M(7),M(8),M(12),M(16),M(20),H(0),H(4),H(5),H(7),H(12),H(20)};
    alignas(64) u64 v[25*8],a[25*8];
    for(auto k:kernels){
        for(unsigned r=0;r<256;r++){
            for(unsigned i=0;i<25*k.lanes;i++)v[i]=a[i]=r?rng():0;
            k.run(v,rc);
            for(unsigned j=0;j<k.lanes;j++){
                u64 x[25];
                for(int i=0;i<25;i++)x[i]=a[i*k.lanes+j];
                permute_ref(x);
                for(int i=0;i<25;i++)if(x[i]!=v[i*k.lanes+j]){
                    std::cerr<<"differential check failed id "<<k.id<<" trial "<<r<<", word "<<i<<"\n";return 1;
                }
            }
        }
    }
    std::cout<<"mode,lanes,iteration,ns_per_state\n"<<std::setprecision(10);
    using Clock=std::chrono::steady_clock;
    for(int r=0;r<9;r++){
        std::shuffle(std::begin(kernels),std::end(kernels),rng);
        for(auto k:kernels){
            for(unsigned j=0;j<1024;j++)k.run(v,rc);
            unsigned n=32768/k.lanes;
            auto t=Clock::now();
            for(unsigned i=0;i<n;i++)k.run(v,rc);
            double ns=std::chrono::duration<double>(Clock::now()-t).count()*1e9/n/k.lanes;
            std::cout<<k.id<<','<<k.lanes<<','<<r<<','<<ns<<'\n';
        }
    }
}
