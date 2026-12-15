#pragma once
// Keccak-f[1600], little-endian targets. Rate 1088, capacity 512.
// Legacy Keccak-256 for public hashes, SHAKE256 for secret expansion.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <vector>
#include <string>
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little-endian host required");
namespace hf {
using byte=uint8_t;
using u64=uint64_t;
using u32=uint32_t;
template<size_t N> using Bytes=std::array<byte,N>;
using B32=Bytes<32>;
using Vec=std::vector<byte>;
inline void big32(byte* d, uint32_t w) {
  d[0]=w>>24; d[1]=w>>16; d[2]=w>>8; d[3]=w;
}
inline uint32_t int32(const byte* d) {
  return uint32_t(d[0])<<24 | uint32_t(d[1])<<16 | uint32_t(d[2])<<8 | uint32_t(d[3]);
}
inline void check(bool cond,const char* msg) {
  if (!cond) throw std::invalid_argument(msg);
}
inline u64 rotl(u64 x,int n){ return (x<<n) | (x>>(64-n)); }
inline void permute(u64 a[25]){
  static constexpr u64 rc[24]={
   0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,
   0x000000000000808bULL,0x0000000080000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
   0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
   0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
   0x8000000000008002ULL,0x8000000000000080ULL,0x000000000000800aULL,0x800000008000000aULL,
   0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL};
  static constexpr int rho[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
  for (int round=0;round<24;round++){
    u64 c[5],d[5],b[25];
    #pragma unroll
    for (int i=0;i<5;i++) c[i]=a[i]^a[i+5]^a[i+10]^a[i+15]^a[i+20];
    #pragma unroll
    for (int i=0;i<5;i++) d[i]=c[(i+4)%5]^rotl(c[(i+1)%5],1);
    #pragma unroll
    for (int i=0;i<25;i++){
      u64 x=a[i]^d[i%5];
      b[i/5+5*((2*(i%5)+3*(i/5))%5)]=i==0?x:rotl(x,rho[i]);
    }
    #pragma unroll
    for (int i=0;i<25;i++) a[i]=b[i]^((~b[i/5*5+(i+1)%5])&b[i/5*5+(i+2)%5]);
    a[0]^=rc[round];
  }
}
struct Span {
  const byte* p;
  size_t n;
  Span(const byte* p,size_t n):p(p),n(n){}
  template<size_t N> Span(const Bytes<N>& a):p(a.data()),n(N){}
  Span(const Vec& a):p(a.data()),n(a.size()){}
};
struct Sponge {
  u64 a[25]={};
  unsigned used=0;
  u64& permutations;
  explicit Sponge(u64& count):permutations(count){}
  void step(){ permute(a);permutations++; }
  void add(Span part){
    size_t n=part.n;
    const byte* p=part.p;
    byte* block=reinterpret_cast<byte*>(a);
    while(n){
      unsigned nb=unsigned(std::min<size_t>(136-used,n));
      unsigned i=0;
      for (;i+8<=nb;i+=8){
        u64 u,v;
        std::memcpy(&u,block+used+i,8);
        std::memcpy(&v,p+i,8);
        u^=v;
        std::memcpy(block+used+i,&u,8);
      }
      for(;i<nb;i++) block[used+i]^=p[i];
      p+=nb; n-=nb; used+=nb;
      if(used==136){step();used=0;}
    }
  }
  void finish(byte suffix,byte* dest,size_t outlen){
    byte* block=reinterpret_cast<byte*>(a);
    block[used]^=suffix;
    block[135]^=0x80;
    do {
      step();
      size_t n=std::min<size_t>(136,outlen);
      if(n)std::memcpy(dest,block,n);
      dest+=n;outlen-=n;
    } while(outlen);
  }
};
struct Hashes {
  u64 p=0, calls=0;
  template<size_t N=32, typename ...Args> Bytes<N> h(const Args&... args){
    static_assert(N<=32,"Keccak-256 output");
    Sponge f(p);(f.add(args),...);
    Bytes<N> out;
    f.finish(1,out.data(),N); calls++;
    return out;
  }
  template<typename ...Args> Vec xof(size_t len,const Args& ...args){
    Vec buf(len);
    Sponge f(p);(f.add(args),...);
    f.finish(31,buf.data(),len); calls++;
    return buf;
  }
};
template<size_t N> inline Bytes<N> read(const byte* src) {
   Bytes<N> out; std::memcpy(out.data(),src,N);return out;
}
template<size_t N> inline void append(Vec& out,const Bytes<N>& v){
    out.insert(out.end(),v.begin(),v.end());
}
inline void append(Vec& out,const Vec& v){out.insert(out.end(),v.begin(),v.end());}
inline Bytes<4> be32(u32 x){Bytes<4> y;big32(y.data(),x);return y;}
} // namespace hf
