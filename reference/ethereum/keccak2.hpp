#pragma once
#include <arm_neon.h>
#include "../code/sponge.hpp"
namespace pairhash {
using namespace hf;
using Duo=uint64x2_t;
inline void __attribute__((always_inline)) keccak2(Duo* __restrict a) {
  static constexpr u64 rc[24]={
   0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,
   0x000000000000808bULL,0x0000000080000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
   0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
   0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
   0x8000000000008002ULL,0x8000000000000080ULL,0x000000000000800aULL,0x800000008000000aULL,
   0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL};

  #pragma clang loop unroll_count(2)
  for(unsigned r=0;r<24;r++){
    Duo c[5],d[5],b[25];
    #pragma unroll
    for(unsigned i=0;i<5;i++)
      c[i]=veor3q_u64(veor3q_u64(a[i],a[i+5],a[i+10]),a[i+15],a[i+20]);
    #pragma unroll
    for(unsigned i=0;i<5;i++)
      d[i]=vrax1q_u64(c[(i+4)%5],c[(i+1)%5]);
    b[0]=vxarq_u64(a[0],d[0],0);
    b[10]=vxarq_u64(a[1],d[1],63);
    b[20]=vxarq_u64(a[2],d[2],2);
    b[5]=vxarq_u64(a[3],d[3],36);
    b[15]=vxarq_u64(a[4],d[4],37);
    b[16]=vxarq_u64(a[5],d[0],28);
    b[1]=vxarq_u64(a[6],d[1],20);
    b[11]=vxarq_u64(a[7],d[2],58);
    b[21]=vxarq_u64(a[8],d[3],9);
    b[6]=vxarq_u64(a[9],d[4],44);
    b[7]=vxarq_u64(a[10],d[0],61);
    b[17]=vxarq_u64(a[11],d[1],54);
    b[2]=vxarq_u64(a[12],d[2],21);
    b[12]=vxarq_u64(a[13],d[3],39);
    b[22]=vxarq_u64(a[14],d[4],25);
    b[23]=vxarq_u64(a[15],d[0],23);
    b[8]=vxarq_u64(a[16],d[1],19);
    b[18]=vxarq_u64(a[17],d[2],49);
    b[3]=vxarq_u64(a[18],d[3],43);
    b[13]=vxarq_u64(a[19],d[4],56);
    b[14]=vxarq_u64(a[20],d[0],46);
    b[24]=vxarq_u64(a[21],d[1],62);
    b[9]=vxarq_u64(a[22],d[2],3);
    b[19]=vxarq_u64(a[23],d[3],8);
    b[4]=vxarq_u64(a[24],d[4],50);
    #pragma unroll
    for (unsigned i=0;i<25;i++)
      a[i]=vbcaxq_u64(b[i],b[i/5*5+(i+2)%5],b[i/5*5+(i+1)%5]);
    a[0]=veorq_u64(a[0],vdupq_n_u64(rc[r]));
  }
}
}
