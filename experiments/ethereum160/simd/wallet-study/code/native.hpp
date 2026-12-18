#pragma once
// Native paths are compiled only when the target enables the required ISA.
// TEST_EIGHT exercises the x8 data layout with a portable reference on Arm.
#if defined(TEST_EIGHT)
#define FAST_EMULATED 1
#elif defined(__aarch64__) && defined(__ARM_FEATURE_SHA3) && !defined(GS_SCALAR)
#include <arm_neon.h>
#define FAST_ARM 1
#elif defined(__x86_64__) && defined(__AVX512F__) && !defined(GS_SCALAR)
#include <immintrin.h>
#define FAST_INTEL 1
#endif

#if defined(FAST_ARM) || defined(FAST_INTEL) || defined(FAST_EMULATED)
#define FAST_NATIVE 1
namespace fast {
using hf::u64;
#ifdef FAST_ARM
#if defined(NEO_MIXED)
using V = u64 __attribute__((vector_size(64)));
constexpr unsigned W=8;
#else
using V=uint64x2_t;
constexpr unsigned W=2;
#endif
__attribute__((noinline)) inline void keccak_arm(void *a, unsigned dual){
    auto k=hf::rc;
    asm volatile(
#include "rounds-arm.inc"
    : [k] "+&r"(k)
    : [p] "r"(a), [dual] "r"(dual)
    : "memory", "v0","v1","v2","v3","v4","v5","v6","v7",
      "v8","v9","v10","v11","v12","v13","v14","v15",
      "v16","v17","v18","v19","v20","v21","v22","v23",
      "v24","v25","v26","v27","v28","v29","v30","v31");
}
#define GRAFT_CAT_INNER(a,b) a##b
#define GRAFT_CAT(a,b) GRAFT_CAT_INNER(a,b)
#ifdef NEO_SCALAR
extern "C" void graft_scalar(void*,const u64*);
#endif
#ifdef NEO_PAIR
extern "C" void GRAFT_CAT(graft_pair_,NEO_PAIR)(void*,const u64*);
inline void keccak(uint64x2_t *a){GRAFT_CAT(graft_pair_,NEO_PAIR)(a,hf::rc);}
#else
inline void keccak(uint64x2_t *a){keccak_arm(a,1);}
#endif
#ifdef NEO_MIXED
extern "C" void GRAFT_CAT(graft_mixed_,NEO_MIXED)(void*,void*);
extern "C" void GRAFT_CAT(graft_stride_,NEO_MIXED)(void*,const u64*);
__attribute__((noinline)) inline void keccak(V *a){
    hf::byte* p=reinterpret_cast<hf::byte*>(a);
    GRAFT_CAT(graft_mixed_,NEO_MIXED)(p,p+48);
    GRAFT_CAT(graft_mixed_,NEO_MIXED)(p+16,p+56);
    GRAFT_CAT(graft_stride_,NEO_MIXED)(p+32,hf::rc);
}
inline V splat(u64 x){return V{x,x,x,x,x,x,x,x};}
#else
inline V splat(u64 x){return vdupq_n_u64(x);}
#endif
#undef GRAFT_CAT
#undef GRAFT_CAT_INNER
#else
using V = u64 __attribute__((vector_size(64)));
constexpr unsigned W=8;
inline V splat(u64 x){return V{x,x,x,x,x,x,x,x};}
#ifdef FAST_INTEL
__attribute__((noinline)) inline void keccak(V *a){
    asm volatile(
#include "rounds-x86.inc"
    :
    : [k] "r"(hf::rc), [p] "r"(a)
    : "memory", "zmm0","zmm1","zmm2","zmm3","zmm4","zmm5","zmm6","zmm7",
      "zmm8","zmm9","zmm10","zmm11","zmm12","zmm13","zmm14","zmm15",
      "zmm16","zmm17","zmm18","zmm19","zmm20","zmm21","zmm22","zmm23",
      "zmm24","zmm25","zmm26","zmm27","zmm28","zmm29","zmm30","zmm31");
}
#include "single.hpp"
#else
__attribute__((noinline)) inline void keccak(V *a){
    for(unsigned j=0;j<W;j++){
        u64 t[25];
        for(unsigned k=0;k<25;k++)t[k]=a[k][j];
        hf::permute_ref(t);
        for(unsigned k=0;k<25;k++)a[k][j]=t[k];
    }
}
#endif
#endif
}
#else
#define FAST_NATIVE 0
#endif
