#include "wallet-study/code/sponge.hpp"
#include <chrono>
#include <iostream>
#include <random>
#include <iomanip>
using namespace hf;
using Kernel=void (*)(u64*);
__attribute__((noinline)) void portable(u64* a){permute_ref(a);}
int main(){
    std::mt19937_64 rng(0x160);
    const Kernel programs[]={portable,fast::keccak_one,cyclic::permutation,cyclic::four};
    alignas(64) u64 a[25],b[25];
    for(unsigned k=0;k<4096;k++){
        for(auto& x:a)x=k?rng():0;
        for(auto fn:programs){
            u64 c[25];
            std::memcpy(b,a,sizeof b);
            std::memcpy(c,a,sizeof c);
            fn(b);permute_ref(c);check(!std::memcmp(b,c,sizeof b),"one-state differential test");
        }
    }
    using Clock=std::chrono::steady_clock;
    int order[]={0,1,2,3};
    std::cout<<"mode,iteration,ns_per_state\n"<<std::setprecision(12);
    for(int r=0;r<21;r++){
        std::shuffle(std::begin(order),std::end(order),rng);
        for(int j:order){
            auto fn=programs[j];for(unsigned k=0;k<4096;k++)fn(b);
            auto t=Clock::now();
            for(unsigned k=0;k<65536;k++)fn(b);
            auto ns=std::chrono::duration<double>(Clock::now()-t).count()*1e9/65536;
            std::cout<<j<<','<<r<<','<<ns<<'\n';
        }
    }
}
