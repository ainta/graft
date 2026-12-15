#pragma once
// A comparable scalar implementation of the upstream reference algorithms.
// Derived from ethereum/lean-sphincs, see LICENSE-MIT. Benchmark only.
#include "../code/sponge.hpp"
namespace leanbench {
using namespace hf;
using L=Bytes<20>;
using Addr=Bytes<22>;
using U=Bytes<40>;
using Tree=std::vector<L>;
constexpr size_t length=6772;
inline Span literal(const char* s){return Span(reinterpret_cast<const byte*>(s),std::strlen(s));}
inline const Span tag=literal("leanSPHINCS");
inline const Span context=literal("leanSPHINCS:160-v1");
inline const Bytes<2> framing={0,18};
inline Addr address(int level,u32 tree,int role,u32 leaf=0,u32 a=0,u32 b=0){
    Addr v{byte(level)};
    big32(v.data()+5,tree); v[9]=byte(role);
    big32(v.data()+10,leaf);big32(v.data()+14,a);big32(v.data()+18,b);
    return v;
}
struct Benchmark:Hashes {
    L P{},root{};
    B32 S,prf;
    int bits;
    std::vector<Tree> cache;
    Tree surrogates;
    B32 digest(L R,const U& m){return h(R,P,root,framing,context,m);}
    static unsigned index(const B32& d){return ((int32(d.data()+22)&0x1ffffff)<<5)|(d[26]&31);}
    static unsigned slot(const B32& d,int k){
        unsigned i=10*k/8,off=10*k%8;
        return (((d[i]<<8)+d[i+1])>>(6-off))&1023;
    }
    U digits(int lay,u32 tree,u32 leaf,const L& child,u32 counter,int& sum){
        B32 d=h(P,address(lay,tree,7,leaf),child,be32(counter));
        U w;sum=0;
        for(int i=0;i<40;i++)sum+=(w[i]=byte((d[i/2]>>(i&1?0:4))&15));
        return w;
    }
    L walk(int lay,u32 tree,u32 leaf,int digit,L x,int i,int end){
        auto a=address(lay,tree,0,leaf,digit);
        for(;i<end;i++){
            a[21]=byte(i);
            x=h<20>(P,a,x);
        }
        return x;
    }
    L wots(int lay,u32 tree,u32 leaf,Vec* sig=nullptr,L child={}){
        U w;
        if(sig){
            for(u64 i=0;;i++){
                check(i<(1ULL<<32),"WOTS limit");
                int sum;w=digits(lay,tree,leaf,child,u32(i),sum);
                if(sum==375){append(*sig,be32(u32(i)));break;}
            }
        }else w.fill(15);
        Vec secret=xof(40*20,P,address(lay,tree,5,leaf),S);
        Bytes<40*20> pk;
        for(int i=0;i<40;i++){
            L x=walk(lay,tree,leaf,i,read<20>(secret.data()+20*i),0,w[i]);
            if(sig)append(*sig,x);else std::memcpy(pk.data()+i*20,x.data(),20);
        }
        return sig?L{}:h<20>(P,address(lay,tree,1,leaf),pk);
    }
    void generate(const B32& seed,int height=10){
        check(height==10||height==20,"profile");
        bits=height; S=seed;
        Bytes<9> cfg{};cfg[8]=byte(bits);
        auto secrets=xof(52,tag,cfg,address(0,0,9),S);
        P=read<20>(secrets.data());prf=read<32>(secrets.data()+20);
        int n=1<<bits;
        cache.clear();surrogates.clear();cache.emplace_back(n);
        for(int j=0;j<n;j++)cache[0][j]=wots(2,0,j);
        for(int z=1;z<=bits;z++){
            n>>=1;cache.emplace_back(n);
            const auto& prior=cache[z-1];
            for(int j=0;j<n;j++)
                cache[z][j]=h<20>(P,address(2,0,2,0,z,j),prior[2*j],prior[2*j+1]);
        }
        root=cache.back()[0];
        if(bits<20){
            Vec aux=xof(20*(20-bits),P,address(2,0,8),S);
            for(int i=0;i<20-bits;i++){
                surrogates.push_back(read<20>(aux.data()+20*i));
                root=h<20>(P,address(2,0,2,0,bits+i+1,0),root,surrogates.back());
            }
        }
    }
    L fors(u32 tree,u32 leaf,const B32& d,Vec& sig){
        Vec roots;roots.reserve(340);
        Tree x(1024);
        for(int k=0;k<17;k++){
            u32 idx=slot(d,k);
            Vec sk=xof(1024*20,P,address(0,tree,6,leaf,0,k<<10),S);
            append(sig,read<20>(sk.data()+idx*20));
            for(int i=0;i<1024;i++)
                x[i]=h<20>(P,address(0,tree,3,leaf,0,(k<<10)+i),Span(sk.data()+i*20,20));
            for(int z=1;z<=10;z++){
                append(sig,x[idx^1]);idx>>=1;
                for(int j=0;j<1024>>z;j++)
                    x[j]=h<20>(P,address(0,tree,3,leaf,z,(k<<(10-z))+j),x[2*j],x[2*j+1]);
            }
            append(roots,x[0]);
        }
        return h<20>(P,address(0,tree,4,leaf),roots);
    }
    Vec sign(const U& m){
        Vec sig;sig.reserve(length);
        L R=h<20>(prf,P,framing,context,m);
        B32 d;
        for(u64 i=0;;i++){
            check(i<(1ULL<<32),"randomizer limit");
            d=digest(R,m);
            if((index(d)>>10)<(1u<<bits))break;
            for(int j=19;j>=0;j--)if(++R[j]) break;
        }
        u32 idx=index(d);
        append(sig,R);
        L child=fors(idx>>5,idx&31,d,sig);
        for(int lay=0;lay<2;lay++){
            u32 tree=idx>>5,k=idx&31;
            wots(lay,tree,k,&sig,child);
            Tree x(32);
            for(int i=0;i<32;i++)x[i]=wots(lay,tree,i);
            for(int z=1;z<=5;z++){
                append(sig,x[k^1]);k>>=1;
                for(int j=0;j<32>>z;j++)
                    x[j]=h<20>(P,address(lay,tree,2,0,z,j),x[2*j],x[2*j+1]);
            }
            idx=tree;child=x[0];
        }
        wots(2,0,idx,&sig,child);
        for(int z=0;z<bits;z++){append(sig,cache[z][idx^1]);idx>>=1;}
        for(const L& s:surrogates)append(sig,s);
        check(sig.size()==length,"lean length");
        return sig;
    }
    bool verify(const U& m,const Vec& s){
        if(s.size()!=length)return false;
        const byte* ptr=s.data();
        auto take=[&](){auto x=read<20>(ptr);ptr+=20;return x;};
        B32 d=digest(take(),m);
        u32 idx=index(d);
        auto join=[&](const Addr& a,const L& x,u32 side){
            L y=take();
            return side&1?h<20>(P,a,y,x):h<20>(P,a,x,y);
        };
        Vec roots;roots.reserve(340);
        for(u32 k=0;k<17;k++){
            u32 j=(k<<10)+slot(d,k);
            L x=h<20>(P,address(0,idx>>5,3,idx&31,0,j),take());
            for(int z=1;z<=10;z++,j>>=1)x=join(address(0,idx>>5,3,idx&31,z,j>>1),x,j);
            append(roots,x);
        }
        L child=h<20>(P,address(0,idx>>5,4,idx&31),roots);
        for(int lay=0;lay<3;lay++){
            int height=lay==2?20:5;
            u32 tree=idx>>height,leaf=idx% (1u<<height);
            int sum;
            U w=digits(lay,tree,leaf,child,int32(ptr),sum);ptr+=4;
            if(sum!=375)return false;
            Bytes<40*20> ends;
            for(int i=0;i<40;i++){
                L z=walk(lay,tree,leaf,i,take(),w[i],15);
                std::memcpy(ends.data()+20*i,z.data(),20);
            }
            child=h<20>(P,address(lay,tree,1,leaf),ends);
            for(int z=1;z<=height;z++,leaf>>=1)
                child=join(address(lay,tree,2,0,z,leaf>>1),child,leaf);
            idx=tree;
        }
        return child==root&&ptr==s.data()+length;
    }
};
} // namespace leanbench
