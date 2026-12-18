#include "wallet-study/code/sponge.hpp"
#include <random>
#include <cstdio>
int main(){
    using namespace hf;
    std::mt19937_64 rng(160);
    for(unsigned j=0;j<4096;j++){
        u64 a[25], b[25];
#if FAST_NATIVE
        fast::V v[25];
        for(auto &x:v)for(unsigned k=0;k<fast::W;k++)x[k]=j?rng():0;
        fast::V old[25];
        std::memcpy(old,v,sizeof v);
        fast::keccak(v);
        for(unsigned k=0;k<fast::W;k++){
            for(unsigned i=0;i<25;i++) a[i]=old[i][k];
            permute_ref(a);
            for(unsigned i=0;i<25;i++) check(a[i]==v[i][k],"vector permutation");
        }
#endif
        for(unsigned i=0;i<25;i++) a[i]=b[i]=j?rng():0;
        permute_ref(b);permute(a);
        check(!std::memcmp(a,b,sizeof a),"one-state permutation");
    }
    std::puts("4096 single and vector permutation tests passed");
}
