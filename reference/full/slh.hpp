#pragma once
// Benchmark implementation of FIPS 205 SHAKE with n=16, deterministic
// pure interface. The draft changes the public parameters, not the API.
// No constant-time guarantee. Test keys only.
#include "common.hpp"
namespace slh {
using namespace both;
using Block=Bytes<16>;
using Nodes=std::vector<Block>;
using Duo16=Two<16>;
using Adr=Bytes<48>; // PK.seed || 32-byte ADRS
inline u64 to_int(const byte* buf,int len) {
    u64 x=0;
    for(int i=0;i<len;i++)x=(x<<8)|buf[i];
    return x;
}
inline u32 bits(const byte* p,int start,int len){
    u32 a=0;
    for(int i=start;i<start+len;i++)a=(a<<1)|((p[i/8]>>(7-(i%8)))&1);
    return a;
}
struct Base {
    Block p;
    int layer;
    u64 tree;
    inline Adr adr(u32 type,u32 kp=0,u32 a=0,u32 b=0)const{
        Adr v{};
        std::memcpy(v.data(),p.data(),16);
        big32(v.data()+16,layer);
        big32(v.data()+24,u32(tree>>32));
        big32(v.data()+28,u32(tree));
        big32(v.data()+32,type);
        big32(v.data()+36,kp);big32(v.data()+40,a);big32(v.data()+44,b);
        return v;
    }
    inline Two<48> consecutive(u32 type,u32 kp,u32 height,u32 first)const{
        return {adr(type,kp,height,first),adr(type,kp,height,first+1)};
    }
    inline Block xmss_parent(Hash& h,int level,u32 i,const Block& l,const Block& r)const{
        return h.shake<16>(adr(2,0,level,i),l,r);
    }
    inline Duo16 xmss_parents(Hash& h,int level,u32 i,const Block* nodes)const{
        return h.pair<31,16>(join(consecutive(2,0,level,i),
                                 Two<32>{join(nodes[0],nodes[1]),join(nodes[2],nodes[3])}));
    }
};
template<int HP,int D,int FA,int K,int LW>
struct Scheme {
    static constexpr int z1=128/LW, w=1<<LW, z2=LW==4?3:4, z=z1+z2;
    static_assert((LW==2||LW==4) && (D-1)*HP<64 && FA<=24,"parameters");
    static constexpr int md=(K*FA+7)/8, it=((D-1)*HP+7)/8, il=(HP+7)/8, m=md+it+il;
    static constexpr int sigbytes=16*(1+K*(1+FA)+D*(z+HP));
    static constexpr u32 mask=(1u<<HP)-1;
    using Word=Bytes<z>;
    using Digest=Bytes<m>;
    Block seed{},prf{},P{},root{};
    Layers<Block> cache;
    Vec pk()const{auto k=join(P,root);return Vec(k.begin(),k.end());}
    void load_seeds(Span data) {
        check(data.n==48||data.n==64,"SLH key");
        seed=hf::read<16>(data.p);prf=hf::read<16>(data.p+16);P=hf::read<16>(data.p+32);
        if(data.n==64)root=hf::read<16>(data.p+48);
    }
    static Word digits(const Block& msg){
        Word v{};
        unsigned sum=0;
        for(int i=0;i<z1;i++){v[i]=bits(msg.data(),LW*i,LW);sum+=w-1-v[i];}
        for(int i=z-1;i>=z1;i--){v[i]=sum&(w-1);sum>>=LW;}
        check(sum==0,"checksum overflow");
        return v;
    }
    static Block walk(Hash& h,const Base& b,u32 kp,int k,Block x,int from,int to){
        for(int j=from;j<to;j++)x=h.shake<16>(b.adr(0,kp,k,j),x);
        return x;
    }
    // Two consecutive XMSS leaves. Both chains use every step.
    Duo16 wots2(Hash& h,const Base& b,u32 i)const{
        Two<z*16> v{};
        for(int k=0;k<z;k++){
            auto x=h.pair<31,16>(join(Two<48>{b.adr(5,i,k),b.adr(5,i+1,k)},bothof(seed)));
            x=walk2<31>(h,Two<48>{b.adr(0,i,k),b.adr(0,i+1,k)},x,w-1);
            for(int j=0;j<2;j++)std::memcpy(v[j].data()+16*k,x[j].data(),16);
        }
        return {h.shake<16>(b.adr(1,i),v[0]),h.shake<16>(b.adr(1,i+1),v[1])};
    }
    Block wots_one(Hash& h,const Base& b,u32 i,Vec* signature=nullptr,Block msg={})const{
        Word wv;
        if(signature)wv=digits(msg);else wv.fill(w-1);
        Bytes<z*16> v{};
        for(int k=0;k<z;k++){
            auto x=walk(h,b,i,k,h.shake<16>(b.adr(5,i,k),seed),0,wv[k]);
            if(signature)append(*signature,x);
            else std::memcpy(v.data()+16*k,x.data(),16);
        }
        return signature?Block{}:h.shake<16>(b.adr(1,i),v);
    }
    static Block wots_check(Hash& h,const Base& b,u32 i,Reader& rd,Block msg){
        auto wv=digits(msg);
        Bytes<z*16> v{};
        std::array<Block,z> pts{};
        std::array<unsigned,z> order{};
        for(unsigned k=0;k<z;k++){pts[k]=rd.take<16>();order[k]=k;}
        std::sort(order.begin(),order.end(),[&](auto a,auto c){return wv[a]<wv[c];});
        for(int k=0;k<z;k+=2){
            auto a=order[k];
            if(k+1==z)pts[a]=walk(h,b,i,a,pts[a],wv[a],w-1);
            else{
                auto c=order[k+1];
                auto span=w-1-wv[c];
                auto pair=walk2<31>(h,Two<48>{b.adr(0,i,a),b.adr(0,i,c)},
                    Duo16{pts[a],pts[c]},span,wv[a],wv[c]);
                pts[a]=walk(h,b,i,a,pair[0],wv[a]+span,w-1);
                pts[c]=pair[1];
            }
        }
        for(int k=0;k<z;k++)std::memcpy(v.data()+16*k,pts[k].data(),16);
        return h.shake<16>(b.adr(1,i),v);
    }
    Layers<Block> tree(Hash& h,const Base& b,unsigned nt)const{
        return maketree<Block>(h,HP,nt,
          [&](Hash& g,u32 i){return wots2(g,b,i);},
          [&](Hash& g,int level,u32 i,const Block* q){return b.xmss_parents(g,level,i,q);},
          [&](Hash& g,int level,u32 i,Block l,Block r){return b.xmss_parent(g,level,i,l,r);});
    }
    void keygen(Hash& h,Span sk,unsigned threads){
        load_seeds(sk);
        cache=tree(h,{P,D-1,0},threads);root=cache[HP][0];
    }
    struct DigestInfo {
        u64 tree;
        u32 leaf;
        std::array<u32,K> indices;
        explicit DigestInfo(const Digest& d):tree(to_int(d.data()+md,it)&((1ULL<<((D-1)*HP))-1)),
                     leaf(u32(to_int(d.data()+md+it,il))&mask){
            for(int j=0;j<K;j++)indices[j]=bits(d.data(),FA*j,FA);
        }
    };
    using Part=std::array<Block,FA+1>;
    using Path=std::array<Part,K>;
    // At entry buf contains consecutive nodes at height from in one tree.
    // At exit it holds the root. Capture siblings as the levels are consumed.
    static Block fold(Hash& h,const Base& b,u32 kp,int from,int to,u32 start,
                      Nodes& buf,u32 selected,Part* path) {
        for(int a=from;a<to;a++){
            u32 n=1u<<(to-a);
            if(path)(*path)[a+1]=buf[((selected>>a) ^ 1u) & (n-1)];
            start>>=1;
            if(n==2){
                buf[0]=h.shake<16>(b.adr(3,kp,a+1,start),buf[0],buf[1]);
            }else for(u32 i=0;i<n/2;i+=2) {
                auto t=h.pair<31,16>(join(b.consecutive(3,kp,a+1,start+i),
                   Two<32>{join(buf[2*i],buf[2*i+1]),join(buf[2*i+2],buf[2*i+3])}));
                buf[i]=t[0];buf[i+1]=t[1];
            }
        }
        return buf[0];
    }
    // Bounded scratch: (2^13) 16-byte nodes per active worker.
    Block fors(Hash& h,const DigestInfo& q,unsigned nt,Vec& out)const{
        constexpr int chunk=FA<13?FA:13;
        constexpr u32 n=1<<chunk, groups=1<<(FA-chunk);
        std::array<Nodes,K> roots;
        for(auto& x:roots)x.resize(groups);
        Path sig{};
        Base b{P,0,q.tree};
        jobs(K*groups,nt,h,[&](Hash& g,u32 part){
            Nodes buf(n);
            u32 j=part/groups,sub=part%groups;
            u32 start=part<<chunk;
            u32 pick=q.indices[j];
            Part* path=(pick>>chunk)==sub?&sig[j]:nullptr;
            for(u32 i=0;i<n;i+=2){
                auto x=g.pair<31,16>(join(b.consecutive(6,q.leaf,0,start+i),bothof(seed)));
                if(path && ((pick&(n-1))>>1)==(i>>1))(*path)[0]=x[pick&1];
                auto y=g.pair<31,16>(join(b.consecutive(3,q.leaf,0,start+i),x));
                buf[i]=y[0];buf[i+1]=y[1];
            }
            roots[j][sub]=fold(g,b,q.leaf,0,chunk,start,buf,pick,path);
        });
        Bytes<K*16> all;
        for(int j=0;j<K;j++){
            auto x=fold(h,b,q.leaf,chunk,FA,j*groups,roots[j],q.indices[j],&sig[j]);
            std::memcpy(all.data()+16*j,x.data(),16);
            for(auto& v:sig[j])append(out,v);
        }
        return h.shake<16>(b.adr(4,q.leaf),all);
    }
    static Block recover(Hash& h,const Base& b,const DigestInfo& q,Reader& rd){
        Bytes<K*16> all;
        for(int j=0;j<K;j++){
            u32 k=(u32(j)<<FA)+q.indices[j];
            Block x=h.shake<16>(b.adr(3,q.leaf,0,k),rd.take<16>());
            for(int d=1;d<=FA;d++){
                Block y=rd.take<16>();
                x=h.shake<16>(b.adr(3,q.leaf,d,k>>1),k&1?y:x,k&1?x:y);
                k>>=1;
            }
            std::memcpy(all.data()+16*j,x.data(),16);
        }
        return h.shake<16>(b.adr(4,q.leaf),all);
    }
    Vec sign(Hash& h,const Vec& msg,const Vec& ctx,unsigned nt)const{
        Vec framed=frame(msg,ctx),out;out.reserve(sigbytes);
        auto R=h.shake<16>(prf,P,framed);append(out,R);
        DigestInfo q(h.shake<m>(R,P,root,framed));
        Block child=fors(h,q,nt,out);
        u64 tree_i=q.tree;u32 leaf=q.leaf;
        for(int j=0;j<D;j++){
            Base b{P,j,tree_i};
            Layers<Block> temp;
            if(j<D-1)temp=tree(h,b,nt);
            const auto& levels=(j==D-1)?cache:temp;
            wots_one(h,b,leaf,&out,child);
            for(int k=0;k<HP;k++){
                Block v=cached(h,levels,k,(leaf>>k)^1,
                          [&](Hash& g,u32 i){return wots_one(g,b,i);},
                          [&](Hash& g,int level,u32 i,Block l,Block r){return b.xmss_parent(g,level,i,l,r);});
                append(out,v);
            }
            child=levels[HP][0];leaf=u32(tree_i)&mask;tree_i>>=HP;
        }
        check(out.size()==sigbytes,"SLH shape");
        return out;
    }
    static bool verify(Hash& h,Span pub,const Vec& msg,const Vec& ctx,const Vec& sig){
        if(pub.n!=32||sig.size()!=sigbytes||ctx.size()>255||msg.size()>UINT32_MAX)return false;
        Block P=hf::read<16>(pub.p),root=hf::read<16>(pub.p+16);
        Reader rd(sig);
        auto R=rd.take<16>();
        DigestInfo q(h.shake<m>(R,P,root,frame(msg,ctx)));
        Block v=recover(h,{P,0,q.tree},q,rd);
        u64 tree_i=q.tree;u32 leaf=q.leaf;
        for(int j=0;j<D;j++){
            Base b{P,j,tree_i};
            v=wots_check(h,b,leaf,rd,v);
            for(int k=1;k<=HP;k++){
                auto y=rd.take<16>();
                v=b.xmss_parent(h,k,leaf>>1,leaf&1?y:v,leaf&1?v:y);
                leaf>>=1;
            }
            leaf=u32(tree_i)&mask;tree_i>>=HP;
        }
        rd.done();
        return v==root;
    }
};
using IPD=Scheme<22,1,24,6,2>;
using Fast=Scheme<3,22,6,33,4>; static_assert(Fast::sigbytes==17088,"128f");
using FIPS=Scheme<9,7,12,14,4>;
static_assert(IPD::sigbytes==3856 && FIPS::sigbytes==7856,"published wire sizes");
}

