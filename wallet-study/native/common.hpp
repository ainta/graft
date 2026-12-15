#pragma once
#include "../code/sponge.hpp"
#if defined(__ARM_FEATURE_SHA3) && defined(__aarch64__) && !defined(GS_SCALAR)
#include "keccak2.hpp"
#define GS_SIMD 1
#else
#define GS_SIMD 0
#endif
#include <thread>
#include <atomic>
#include <chrono>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <sstream>
#include <cassert>
#include <utility>
namespace both {
using namespace hf;
using Clock=std::chrono::steady_clock;
struct Timer {
    Clock::time_point start=Clock::now();
    double elapsed()const{return std::chrono::duration<double>(Clock::now()-start).count();}
};
template<class T>std::string hex(const T& x) {
    std::ostringstream out;
    for(auto v:x) out<<std::hex<<std::setw(2)<<std::setfill('0')<<unsigned(v);
    return out.str();
}
Vec unhex(const std::string& str) {
    check(!(str.size()%2),"hex length");
    Vec v;v.reserve(str.size()/2);
    for(size_t i=0;i<str.size();i+=2)v.push_back(byte(std::stoul(str.substr(i,2),nullptr,16)));
    return v;
}
Vec input(const std::string& path) {
    std::ifstream f(path,std::ios::binary);
    check(bool(f),"cannot open file");
    return Vec(std::istreambuf_iterator<char>(f),{});
}
void output(const std::string& path,Span data) {
    std::ofstream f(path,std::ios::binary);
    if(data.n)f.write(reinterpret_cast<const char*>(data.p),data.n);
    f.close();check(bool(f),"cannot write file");
}
template<size_t N>Bytes<N> exact(Span x){
    check(x.n==N,"length");return hf::read<N>(x.p);
}
template<size_t N>Bytes<N> counter(u32 i){
    static_assert(N>=1 && N<=4,"counter size");
    Bytes<N> v{};
    for(unsigned j=0;j<N;j++)v[N-1-j]=byte(i>>(8*j));
    return v;
}
struct Reader {
    Span data;
    size_t offset=0;
    Reader(Span data):data(data){}
    template<size_t N>Bytes<N> take(){
        check(offset+N<=data.n,"short input");
        auto v=hf::read<N>(data.p+offset);offset+=N;return v;
    }
    void done(){check(data.n==offset,"trailing bytes");}
};
template<class C>inline void sum(C& a,const C& b){
    a.p+=b.p;a.calls+=b.calls;
}
// Deterministic disjoint output ranges. The main thread is one of the workers.
template<class C,class Fn>
void jobs(unsigned count,unsigned threads,C& h,Fn f) {
    check(threads>0 && threads<=256,"thread count");
    if(threads<=1 || count<=1){
        for(unsigned i=0;i<count;i++)f(h,i);
        return;
    }
    threads=std::min(count,threads);
    std::atomic<unsigned> next{0};
    std::vector<std::thread> workers;
    std::vector<C> counts(threads);
    std::vector<std::exception_ptr> errors(threads);
    auto run=[&](unsigned slot) {
        try {
            C local;
            for(;;){
                unsigned j=next.fetch_add(1,std::memory_order_relaxed);
                if(j>=count)break;
                f(local,j);
            }
            counts[slot]=local;
        }catch(...){errors[slot]=std::current_exception();}
    };
    for(unsigned k=1;k<threads;k++)workers.emplace_back(run,k);
    run(0);
    for(auto& w:workers)w.join();
    for(auto& err:errors)if(err)std::rethrow_exception(err);
    for(auto& x:counts)sum(h,x);
}
template<size_t N>using Two=std::array<Bytes<N>,2>;
template<size_t N,size_t M>inline Bytes<N+M> join(const Bytes<N>& x,const Bytes<M>& y){
    Bytes<N+M> z;
    std::memcpy(z.data(),x.data(),N);
    std::memcpy(z.data()+N,y.data(),M);
    return z;
}
template<size_t N,size_t M>inline Two<N+M> join(const Two<N>& x,const Two<M>& y) {
    return {join(x[0],y[0]),join(x[1],y[1])};
}
template<size_t N>inline Two<N> bothof(const Bytes<N>& x){return {x,x};}
struct Hash:Hashes {
    template<size_t N,typename ...Args> Bytes<N> shake(const Args& ...args){
        Bytes<N> y;Sponge f(p);(f.add(args),...);
        f.finish(31,y.data(),N);calls++;return y;
    }
    // Exactly one padded rate block and one output block in each lane.
    template<byte S,size_t N,size_t Len>inline Two<N> pair(const Two<Len>& data) {
        static_assert(Len<136 && N<=136 && (S==31 || (S==1 && N<=32)),"one block");
        Two<N> y;
#if GS_SIMD
        using namespace pairhash;
        Duo a[25];
        #pragma unroll
        for(unsigned i=0;i<25;i++){
            u64 x=0,z=0;
            if(i*8<Len) {
                size_t nb=std::min<size_t>(8,Len-i*8);
                std::memcpy(&x,data[0].data()+i*8,nb);
                std::memcpy(&z,data[1].data()+i*8,nb);
            }
            u64 pad=i==Len/8 ? u64(S)<<(8*(Len%8)):0;
            if(i==16)pad|=u64(1)<<63;
            a[i]=Duo{x|pad,z|pad};
        }
        keccak2(a);
        #pragma unroll
        for(unsigned i=0;i<(N+7)/8;i++){
            u64 x=a[i][0],z=a[i][1];
            size_t n=std::min<size_t>(8,N-8*i);
            std::memcpy(y[0].data()+8*i,&x,n);
            std::memcpy(y[1].data()+8*i,&z,n);
        }
        p+=2;calls+=2;
#else
        for(int i=0;i<2;i++){
            Sponge f(p);f.add(data[i]);f.finish(S,y[i].data(),N);calls++;
        }
#endif
        return y;
    }
};
// Equal-length chains with the step in the final address byte.
// Layout common to all three benchmark families. The only varying
// input lanes are the counter and the previous truncated digest.
template<byte S,size_t Len,size_t N>
inline Two<N> walk2(Hash& h,Two<Len> a,Two<N> x,int steps){
    static_assert((Len%8==0 || (Len==42 && N==20)) && Len<=48 && N>=16 && N<=21,"short chain layout");
    if(steps==0)return x;
#if GS_SIMD
    using namespace pairhash;
    constexpr int base=Len/8;
    Duo header[base];
    #pragma unroll
    for(int i=0;i<base;i++){
        u64 l,r;
        std::memcpy(&l,a[0].data()+8*i,8);std::memcpy(&r,a[1].data()+8*i,8);
        header[i]=Duo{l,r};
    }
    Duo data[3];
    #pragma unroll
    for(unsigned i=0;i<3;i++){
        u64 l=0,r=0;
        if(i*8<N){
            std::memcpy(&l,x[0].data()+8*i,std::min<size_t>(N-8*i,8));
            std::memcpy(&r,x[1].data()+8*i,std::min<size_t>(N-8*i,8));
        }
        data[i]=Duo{l,r};
    }
    constexpr u64 mask=N==21?0xc0ffffffffull:(N==20?0xffffffffull:N==19?0xc0ffff:(N==17?192:(N==18?65535:0)));
    constexpr u64 pad=static_cast<u64>(S)<<(8*(N-16));
    Duo end{};
    if constexpr(Len==42) {
        // Two final address bytes. Only the last byte changes during the chain.
        end=Duo{a[0][40],a[1][40]};
    }
    for(int j=0;j<steps;j++){
        Duo y[25]{};
        #pragma unroll
        for(int i=0;i<base-1;i++)y[i]=header[i];
        if constexpr(Len==42) {
            y[base-1]=header[base-1];
            y[base]=end | vdupq_n_u64(u64(j)<<8) | (data[0]<<16);
            y[base+1]=(data[0]>>48) | (data[1]<<16);
            y[base+2]=(data[1]>>48) | (data[2]<<16) | vdupq_n_u64(u64(S)<<48);
        } else {
        y[base-1]=header[base-1]|vdupq_n_u64(u64(j)<<56);
        y[base]=data[0];y[base+1]=data[1];
        y[base+2]=data[2]|vdupq_n_u64(pad);
        }
        y[16]=vdupq_n_u64(u64(1)<<63);
        keccak2(y);
        data[0]=y[0];data[1]=y[1];data[2]=y[2]&vdupq_n_u64(mask);
    }
    #pragma unroll
    for(unsigned i=0;i<3;i++)if(i*8<N){
        u64 l=data[i][0],r=data[i][1];
        size_t b=std::min<size_t>(N-8*i,8);
        std::memcpy(x[0].data()+8*i,&l,b);std::memcpy(x[1].data()+8*i,&r,b);
    }
    h.p+=2*steps;h.calls+=2*steps;
#else
    for(int j=0;j<steps;j++){
        a[0].back()=a[1].back()=byte(j);
        x=h.pair<S,N>(join(a,x));
        if constexpr(N==17||N==19||N==21){x[0][N-1]&=192;x[1][N-1]&=192;}
    }
#endif
    return x;
}

template<size_t N>Bytes<N> seq(unsigned start){
    Bytes<N> v;for(size_t i=0;i<N;i++)v[i]=byte(i+start);return v;
}
Vec frame(const Vec& msg,const Vec& ctx){
    check(ctx.size()<=255 && msg.size()<=UINT32_MAX,"message or context too long");
    Vec framed;framed.reserve(2+ctx.size()+msg.size());
    framed.push_back(0);framed.push_back(byte(ctx.size()));
    append(framed,ctx);append(framed,msg);
    return framed;
}
inline Vec sample_msg(u32 i){
    auto a=seq<40>(0);auto q=be32(i);
    for(int k=0;k<4;k++)a[k+36]^=q[k];
    return Vec(a.begin(),a.end());
}
template<class Point>using Layers=std::vector<std::vector<Point>>;
// Retain public tree levels at the selected maximum depth, then every stride levels.
template<class Point,class LeafFn,class PairFn,class SingleFn>
Layers<Point> maketree(Hash& h,int levels,unsigned nt,LeafFn leaf,PairFn pair,SingleFn one,int stride=2,int deepest=20) {
    Layers<Point> tree(levels+1);
    unsigned n=1u<<levels;
    tree[0].resize(n);
    constexpr unsigned block=128;
    jobs((n+block-1)/block,nt,h,[&](Hash& H,unsigned k) {
        for(unsigned i=k*block;i<std::min(n,(k+1)*block);i+=2) {
            auto p=leaf(H,i);
            tree[0][i]=p[0];tree[0][i+1]=p[1];
        }
    });
    for(int j=1;j<=levels;j++){
        n>>=1;
        auto& before=tree[j-1];auto& now=tree[j];
        now.resize(n);
        if(n==1)now[0]=one(h,j,0,before[0],before[1]);
        else jobs((n+block-1)/block,nt,h,[&](Hash& H,unsigned k){
            for(unsigned i=k*block;i<std::min(n,(k+1)*block);i+=2) {
                auto p=pair(H,j,i,before.data()+2*i);
                now[i]=p[0];now[i+1]=p[1];
            }
        });
        if((deepest-(levels-j+1))%stride || levels-j+1>deepest)std::vector<Point>().swap(before);
    }
    return tree;
}
template<class Point>size_t cache_bytes(const Layers<Point>& tree) {
    size_t n=0;
    for(size_t i=0;i+1<tree.size();i++)n+=tree[i].size();
    return n*sizeof(Point);
}
template<class Point,class LeafFn,class ParentFn>
Point cached(Hash& h,const Layers<Point>& tree,int j,u32 i,LeafFn leaf,ParentFn parent) {
    if(!tree.at(j).empty())return tree.at(j).at(i);
    if(!j)return leaf(h,i);
    auto l=cached(h,tree,j-1,2*i,leaf,parent);
    auto r=cached(h,tree,j-1,2*i+1,leaf,parent);
    return parent(h,j,i,l,r);
}
}

