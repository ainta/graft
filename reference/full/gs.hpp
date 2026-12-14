#pragma once
// Complete limited-use candidate. Prototype for reproducible measurements,
// not hardened against side channels or physical faults.
#include "common.hpp"
#include <functional>
namespace gs {
using namespace both;
#ifndef GS_WIDE
#define GS_WIDE 0
#endif
constexpr unsigned width=GS_WIDE?19:17;
constexpr unsigned bits=width*8-6;
constexpr int stride=GS_WIDE?3:2;
constexpr u64 cap=u64(1)<<32;
using Point=Bytes<width>;
using Prefix=Bytes<21>;
using Nodes=std::vector<Point>;
using Pair=Two<width>;
using Salt=Bytes<24>;
using Digest=Bytes<32>;
using Message=Bytes<36>;
using Key=Bytes<21+width>;
struct OneTime { std::vector<uint16_t> w; unsigned T; B32 wlimit; };
struct Parameters {
    int id;
    std::string name;
    int a,b,L,u,r;
    Vec caps,pos;
    int e;
    std::vector<OneTime> ots;
    unsigned N,wire,guards;
    Digest limit;

    u64 cache,keygen,sign_fixed,verify;
    Vec heights;
    int height()const{int k=b;for(int z:heights)k+=z;return k;}
    int header()const{return 28+4*int(heights.size());}
    int owners(int j)const{return 1<<(j?L:u);}
    int slots()const{return 1<<L;}
    int m()const{return int(caps.size());}
    int count()const{int n=height()+u+r*m(); for(auto& c:ots)n+=int(c.w.size());return n;}
};
#ifndef GP_PARAMS
#define GP_PARAMS "params.inc"
#endif
#include GP_PARAMS
const Parameters& profile(unsigned id) {
    for(auto& q:profiles)if(unsigned(q.id)==id)return q;
    throw std::invalid_argument("parameter id");
}
enum Role:byte { PREFIX=1,SALT=2,MESSAGE=3,PREHASH=4,STARTS=10,GUARD=11,EDGE=12,NODE=13,
  OWNERS=14, WSEEDS=20, WSTEP=21, WLEAF=22, WCODE=23, PARENT=24 };
inline Point norm(Point x){x[width-1]&=192;return x;}
inline Pair norm(Pair x){x[0][width-1]&=192;x[1][width-1]&=192;return x;}
using Addr=Bytes<40>;
inline Addr address(const Parameters& p,const Prefix& prefix,int role,u64 i=0,int x=0,int y=0,int z=0,int w=0,int v=0){
    Addr a{0x47,0x50,4,byte(p.id)};
    std::memcpy(a.data()+4,prefix.data(),21);
    a[25]=role;big32(a.data()+26,u32(i>>32));big32(a.data()+30,u32(i));
    a[34]=x;a[35]=y;a[36]=z>>8;a[37]=z;a[38]=w;a[39]=v;
    return a;
}
inline Vec pack(const Nodes& nodes){
    Vec out;out.reserve((nodes.size()*bits+7)/8);
    unsigned v=0,n=0;
    for(auto& a:nodes){
        check(!(a[width-1]&63),"invalid label padding");
        for(unsigned j=0;j<width-1;j++){
            v=(v<<8)|a[j];out.push_back(byte(v>>n));
        }
        v=(v<<2)|(a[width-1]>>6);n+=2;
        if(n==8){out.push_back(byte(v));n=0;}
    }
    if(n)out.push_back(byte(v<<(8-n)));
    return out;
}
inline Nodes unpack(Span data,unsigned count) {
    check(data.n==(bits*count+7)/8,"length");
    unsigned unused=8*data.n-bits*count;
    check(!unused || (data.p[data.n-1]&((1u<<unused)-1))==0,"non-canonical padding");
    Nodes out(count);
    size_t start=0;
    for(auto& a:out){
        unsigned r=start%8;
        auto p=data.p+start/8;
        for(unsigned i=0;i<width-1;i++)a[i]=byte((unsigned(p[i])<<r)|(p[i+1]>>(8-r)));
        a[width-1]=byte((p[width-1]<<r)&192);
        start+=bits;
    }
    return out;
}
template<size_t N>struct Number {
    static_assert(N%4==0,"integer bytes");
    std::array<u32,N/4> a{};
    unsigned first=0;
    Number(const Bytes<N>& x){
        for(unsigned i=0;i<N/4;i++)a[i]=int32(x.data()+i*4);
    }
    u32 digit(u32 b){
        u64 r=0;
        for(unsigned i=first;i<N/4;i++){
            u64 t=(r<<32)+a[i];
            a[i]=u32(t/b);r=t-u64(a[i])*b;
        }
        while(first<N/4 && a[first]==0)first++;
        return u32(r);
    }
};
struct Group {
    u32 radix;
    unsigned start,n;
    u32 product;
};
struct Route {
    u64 index;
    std::vector<unsigned> owners,words;
};
struct Stats{
    u32 msg=0,wots=0;
    u64 logical=0,extra=0;
};
struct Scheme {
    const Parameters& p;
    Prefix P{};
    Point root{};
    B32 seed{};
    Layers<Point> cache;
    std::vector<Vec> words;
    std::vector<std::vector<Group>> groups;
    std::array<Vec,8> guards;
    std::vector<unsigned> layer_base;
    unsigned owner_stride=0;
    explicit Scheme(const Parameters& parms):p(parms){
        Vec v;
        std::function<void(int,int)> gen=[&](int j,int left){
            if(j==p.m()){
                if(!left)words.push_back(v);
                return;
            }
            for(int h=0;h<=p.caps[j]&&h<=left;h++){
                v.push_back(byte(h));gen(j+1,left-h);v.pop_back();
            }
        };
        gen(0,p.e);
        check(words.size()==p.N,"word count");
        groups.resize(p.ots.size());
        for(unsigned tier=0;tier<p.ots.size();tier++)for(unsigned j=0;j<p.ots[tier].w.size();){
            u32 b=1+p.ots[tier].w[j],v0=1;
            unsigned k=j;
            while(j<p.ots[tier].w.size() && p.ots[tier].w[j]+1u==b && v0<=UINT32_MAX/b){v0*=b;j++;}
            groups[tier].push_back({b,k,j-k,v0});
        }
        for(int i=p.L;i<p.m();i++){
            unsigned d=p.pos[i-p.L];guards.at(d).push_back(byte(i));owner_stride+=1u<<d;
        }
        unsigned off=0;
        layer_base.resize(p.r);
        for(int j=p.r-1;j>=0;j--){layer_base[j]=off;off+=p.owners(j)*owner_stride;}
        check(off==p.guards,"expansion dimension");
    }
    inline Addr A(int role,u64 i=0,int x=0,int y=0,int z=0,int w=0,int v=0)const{
        return address(p,P,role,i,x,y,z,w,v);
    }
    Key pk()const{return join(P,root);}
    void setup(Hash& h,const B32& s){
        seed=s;P=h.h<21>(address(p,{},PREFIX),seed);
    }
    Point chain(Hash& h,Addr a,Point x,int from,int to)const{
        for(int j=from;j<to;j++){
            if(a[25]==WSTEP)a[38]=byte(j>>8);
            a[39]=byte(j);
            x=norm(h.h<width>(a,x));
        }
        return x;
    }
    Pair steps(Hash& h,Two<40> a,Pair x,int steps,Point* save=nullptr,int lane=-1,int which=-1)const{
        if(!save)return walk2<1>(h,a,x,steps);
        if(which==0 && lane>=0)*save=x[lane];
        for(int j=0;j<steps;j++){
            if(a[0][25]==WSTEP)a[0][38]=a[1][38]=byte(j>>8);
            a[0][39]=a[1][39]=byte(j);
            x=norm(h.pair<1,width>(join(a,x)));
            if(which==j+1 && lane>=0)*save=x[lane];
        }
        return x;
    }
    Pair keys(Hash& h,u64 first,int tier)const{
        auto one=h.xof(width*p.ots[tier].w.size(),A(WSEEDS,first,tier),seed);
        auto two=h.xof(width*p.ots[tier].w.size(),A(WSEEDS,first+1,tier),seed);
        Two<width*64> out{};
        for(unsigned i=0;i<p.ots[tier].w.size();i++){
            Pair x=norm(Pair{hf::read<width>(one.data()+i*width),hf::read<width>(two.data()+i*width)});
            auto result=steps(h,{A(WSTEP,first,tier,i),A(WSTEP,first+1,tier,i)},x,p.ots[tier].w[i]);
            for(int j=0;j<2;j++)std::memcpy(out[j].data()+i*width,result[j].data(),width);
        }
        return {norm(h.h<width>(A(WLEAF,first,tier),Span(out[0].data(),one.size()))),
                norm(h.h<width>(A(WLEAF,first+1,tier),Span(out[1].data(),two.size())))};
    }
    Point leaf(Hash& h,u64 i,int tier)const{
        auto v=h.xof(width*p.ots[tier].w.size(),A(WSEEDS,i,tier),seed);
        for(unsigned k=0;k<p.ots[tier].w.size();k++){
            Point x=norm(hf::read<width>(v.data()+k*width));
            x=chain(h,A(WSTEP,i,tier,k),x,0,p.ots[tier].w[k]);
            std::memcpy(v.data()+width*k,x.data(),width);
        }
        return norm(h.h<width>(A(WLEAF,i,tier),v));
    }
    Point parent(Hash& h,int level,u64 i,const Point& l,const Point& r,int layer=0)const{
        return norm(h.h<width>(A(PARENT,i,layer,level),l,r));
    }
    Layers<Point> tree(Hash& h,unsigned threads,int tier,u64 base)const{
        int height=p.heights[tier];
        return maketree<Point>(h,height,threads,
            [&](Hash& g,u32 i){return keys(g,base+i,tier);},
            [&](Hash& g,int z,u32 i,const Point* q){
                u64 k=(base>>z)+i;
                return norm(g.pair<1,width>(join(Two<40>{A(PARENT,k,tier+2,z),A(PARENT,k+1,tier+2,z)},
                       Two<2*width>{join(q[0],q[1]),join(q[2],q[3])})));
            },
            [&](Hash& g,int z,u32 i,const Point& l,const Point& r){return parent(g,z,(base>>z)+i,l,r,tier+2);},
             tier+1==int(p.heights.size())?stride:1);
    }
    void keygen(Hash& h,const B32& s,unsigned threads) {
        for(auto& w:p.ots)check(w.w.size()<=64,"chain count");
        check(p.ots.size()==p.heights.size() && p.height()>=51 && p.height()<=64 && !p.heights.empty() && p.heights.back()==p.a,"GP4 parameters");
        setup(h,s);
        cache=tree(h,threads,int(p.heights.size())-1,0);
        root=cache[p.a].at(0);
        check(cache_bytes(cache)==p.cache,"cache dimensions");
    }
    Point auth(Hash& h,int z,u32 i)const{
        const int t=int(p.heights.size())-1;
        return cached(h,cache,z,i,[&](Hash& g,u32 k){return leaf(g,k,t);},
                 [&](Hash& g,int w,u32 k,const Point& a,const Point& b){return parent(g,w,k,a,b,t+2);});
    }
    Route decode(const Digest& d)const{
        check(d<p.limit,"challenge filter");
        Number<32> val(d);
        Route r;
        r.index=val.digit(1u<<30);
        r.index|=u64(val.digit(1u<<20))<<30;
        r.index|=u64(val.digit(1u<<(p.height()-50)))<<50;
        r.owners.push_back(val.digit(1u<<p.u));
        for(int i=0;i<p.r;i++){
            r.owners.push_back(val.digit(p.slots()));
            r.words.push_back(val.digit(p.N));
        }
        return r;
    }
    bool code(const B32& digest,std::vector<uint16_t>& v,int tier)const{
        if(p.ots[tier].wlimit!=B32{} && digest>=p.ots[tier].wlimit)return false;
        Number<32> val(digest);
        unsigned sum=0;
        for(auto g:groups[tier]){
            u32 m=val.digit(g.product);
            for(unsigned i=0;i<g.n;i++){
                auto k=m%g.radix;m/=g.radix;
                v[g.start+i]=uint16_t(k);sum+=k;
            }
        }
        return sum==p.ots[tier].T;
    }
    Route challenge(Hash& h,const Message& m,const Salt& salt,Stats& info)const{
        auto a=join(join(join(A(MESSAGE),root),m),salt);
        for(u64 k=0;k<cap;k+=2){
            auto y=h.pair<1,32>(join(bothof(a),Two<4>{be32(u32(k)),be32(u32(k+1))}));
            for(int j=0;j<2;j++)if(y[j]<p.limit){
                info.msg=u32(k+j);info.extra+=1-j;return decode(y[j]);
            }
        }
        throw std::runtime_error("message trial cap");
    }
    std::vector<uint16_t> bind(Hash& h,u64 i,const Point& x,Stats& info,int tier)const{
        auto a=join(A(WCODE,i,tier),x);
        std::vector<uint16_t> v(p.ots[tier].w.size());
        for(u64 k=0;k<cap;k+=2){
            auto d=h.pair<1,32>(join(bothof(a),Two<4>{be32(u32(k)),be32(u32(k+1))}));
            for(int j=0;j<2;j++)if(code(d[j],v,tier)){
                info.wots=u32(k+j);info.extra+=1-j;return v;
            }
        }
        throw std::runtime_error("one-time trial cap");
    }
    void wsign(Hash& h,u64 i,const Point& x,Nodes& points,Stats& info,int tier)const{
        auto digits=bind(h,i,x,info,tier);
        auto v=h.xof(width*p.ots[tier].w.size(),A(WSEEDS,i,tier),seed);
        for(unsigned k=0;k<digits.size();k++){
            Point y=norm(hf::read<width>(v.data()+k*width));
            points.push_back(chain(h,A(WSTEP,i,tier,k),y,0,p.ots[tier].w[k]-digits[k]));
        }
    }

    struct Graph {
        u64 index;
        Vec starts;
        Nodes prev,now;
    };
    inline Two<40> owner_addr(int role,u64 index,int layer,int first,int heap,int digit=0)const{
        auto a=A(role,index,layer,first,heap,digit);
        auto b=a;b[35]++;
        return {a,b};
    }
    template<unsigned count> static Pair raw(Hash& h,const Two<40>& addr,const std::array<Pair,5>& vals){
        Two<40+width*count> blocks;
        for(unsigned lane=0;lane<2;lane++){
            std::memcpy(blocks[lane].data(),addr[lane].data(),40);
            for(unsigned i=0;i<count;i++)
                std::memcpy(blocks[lane].data()+40+width*i,vals[i][lane].data(),width);
        }
        return norm(h.pair<1,width>(blocks));
    }
    // Nodes in decreasing heap order, including the shared-successor leaves.
    void owner_pair(Hash& h,Graph& g,int layer,unsigned first,const Route& route,Nodes& points)const{
        const unsigned t=p.slots(),slot=route.owners[layer+1];
        const auto& word=words[route.words[layer]];
        int choice=g.index==route.index && route.owners[layer]/2==first/2?int(route.owners[layer]&1u):-1;
        std::array<Pair,256> tree;
        const byte* start=g.starts.data()+width*(layer_base[layer]+first*owner_stride);
        for(int depth=p.L;depth>=0;depth--){
            const unsigned begin=1u<<depth;
            const unsigned selected=(t+slot)>>(p.L-depth);
            for(unsigned v=2*begin-1;v>=begin;v--){
                std::array<Pair,5> payload;
                int n=0;
                for(int d:guards[depth]){
                    Pair x=norm(Pair{hf::read<width>(start),hf::read<width>(start+owner_stride*width)});
                    start+=width;
                    Point* save=choice>=0 && v==selected?&points[layer*p.m()+d]:nullptr;
                    payload[n++]=steps(h,owner_addr(GUARD,g.index,layer,first,v,d),x,p.caps[d],
                                       save,save?choice:-1,p.caps[d]-word[d]);
                }
                if(depth<p.L){payload[n++]=tree[v*2];payload[n++]=tree[v*2+1];}
                else if(layer<p.r-1)payload[n++]=bothof(g.prev[v-t]);
                auto a=owner_addr(NODE,g.index,layer,first,v);
                Pair x;
                switch(n) {
                    case 1:x=raw<1>(h,a,payload);break;
                    case 2:x=raw<2>(h,a,payload);break;
                    case 3:x=raw<3>(h,a,payload);break;
                    case 4:x=raw<4>(h,a,payload);break;
                    case 5:x=raw<5>(h,a,payload);break;
                    default:throw std::runtime_error("raw shape");
                }
                if(depth){
                    int j=depth-1;
                    Point* save=choice>=0 && v==(selected^1u)?&points[layer*p.m()+j]:nullptr;
                    x=steps(h,owner_addr(EDGE,g.index,layer,first,v),x,p.caps[j],
                            save,save?choice:-1,p.caps[j]-word[j]);
                }
                tree[v]=x;
            }
        }
        g.now[first]=tree[1][0];g.now[first+1]=tree[1][1];
    }
    Point forest(Hash& h,const Route& route,Nodes& points,unsigned threads)const{
        unsigned count=1u<<p.b;
        std::vector<Graph> graphs(count);
        u64 base=(route.index>>p.b)<<p.b;
        jobs(count,threads,h,[&](Hash& q,unsigned k){
            Graph& g=graphs[k];g.index=base+k;
            g.starts=q.xof(width*p.guards,A(STARTS,g.index),seed);
        });
        points.resize(p.r*p.m());
        for(int j=p.r-1;j>=0;j--){
            unsigned num=p.owners(j);
            for(auto& g:graphs)g.now.resize(num);
            jobs(count*(num/2),threads,h,[&](Hash& q,unsigned job){
                owner_pair(q,graphs[(job*2)/num],j,(job*2)%num,route,points);
            });
            for(auto& g:graphs)g.prev.swap(g.now);
        }
        Nodes roots;
        for(auto& g:graphs){
            auto& y=g.prev;
            u32 z=route.owners[0];
            for(unsigned n=y.size();n>=2;n/=2){
                if(g.index==route.index)points.push_back(y[z^1u]);
                for(unsigned j=0;j<n/2;j++)y[j]=norm(h.h<width>(A(OWNERS,g.index,0,0,n/2+j),y[2*j],y[2*j+1]));
                z>>=1;
            }
            roots.push_back(y[0]);
        }
        for(int j=1;j<=p.b;j++){
            u32 u=u32(route.index-base)>>(j-1);
            points.push_back(roots[u^1u]);
            for(unsigned k=0;k<count/2;k++)roots[k]=parent(h,j,(base>>j)+k,roots[2*k],roots[2*k+1],1);
            count/=2;
        }
        return roots[0];
    }
    Vec sign(Hash& h,const Vec& msg,const Vec& ctx,unsigned threads,Stats& info)const{
        check(threads>0 && cache.size()==size_t(p.a+1),"signing cache");
        u64 before=h.p;
        info={};
        check(msg.size()==36 && ctx.empty(),"GP4 takes a 36-byte message");
        Message m=exact<36>(msg);
        auto salt=h.shake<24>(A(SALT),seed,m);
        Route route=challenge(h,m,salt,info);
        Nodes points;
        points.reserve(p.count());
        auto child=forest(h,route,points,threads);
        u64 i=route.index>>p.b;
        // Each OTS leaf is a pure function of the seed and its address.
        // Build all lower trees in one work queue, then bind their children.
        const unsigned d=unsigned(p.heights.size());
        std::vector<Layers<Point>> sub(d-1);
        std::vector<u64> index(d),base(d);
        std::vector<std::pair<unsigned,unsigned>> plan;
        for(unsigned t=0;t<d;t++){
            int height=p.heights[t];
            index[t]=i;base[t]=(i>>height)<<height;
            i>>=height;
            if(t+1==d){check(!base[t],"top layer");continue;}
            unsigned n=1u<<height;
            sub[t].resize(height+1);
            sub[t][0].resize(n);
            for(unsigned j=0;j<n;j+=2)plan.emplace_back(t,j);
        }
        jobs(unsigned(plan.size()),threads,h,[&](Hash& g,unsigned start){
            auto [t,j]=plan[start];
            auto ends=keys(g,base[t]+j,t);
            sub[t][0][j]=ends[0];sub[t][0][j+1]=ends[1];
        });
        std::vector<Point> children(d);
        children[0]=child;
        std::vector<Stats> counters(d);
        std::vector<Nodes> parts(d);
        jobs(d,threads,h,[&](Hash& g,unsigned t){
            if(t>0){
                unsigned u=t-1;
                auto& nodes=sub[u];
                for(int j=1;j<=p.heights[u];j++){
                    auto& row=nodes[j];auto& prev=nodes[j-1];
                    unsigned n=unsigned(prev.size())/2;
                    row.resize(n);
                    if(n==1)row[0]=parent(g,j,base[u]>>j,prev[0],prev[1],u+2);
                    else for(unsigned k=0;k<n;k+=2){
                        u64 at=(base[u]>>j)+k;
                        auto data=join(Two<40>{A(PARENT,at,u+2,j),A(PARENT,at+1,u+2,j)},
                           Two<2*width>{join(prev[2*k],prev[2*k+1]),join(prev[2*k+2],prev[2*k+3])});
                        auto v=norm(g.pair<1,width>(data));
                        row[k]=v[0];row[k+1]=v[1];
                    }
                }
                children[t]=nodes.back()[0];
            }
            wsign(g,index[t],children[t],parts[t],counters[t],t);
        });
        Vec out;out.reserve(p.wire);
        append(out,salt);append(out,be32(info.msg));
        u64 trials=u64(info.msg)+1;
        for(unsigned t=0;t<d;t++){
            info.extra+=counters[t].extra;info.wots=counters[t].wots;
            append(out,be32(info.wots));trials+=1+u64(info.wots);
            points.insert(points.end(),parts[t].begin(),parts[t].end());
            const u32 ix=u32(index[t]-base[t]);
            for(int j=0;j<p.heights[t];j++){
                unsigned z=(ix>>j)^1;
                points.push_back(t+1==d?auth(h,j,z):sub[t][j][z]);
            }
        }
        check(points.size()==size_t(p.count()),"point count");
        append(out,pack(points));
        check(out.size()==p.wire,"wire length");
        info.logical=p.sign_fixed+trials;
        check(h.p-before==info.logical+info.extra,"sign work");
        return out;
    }
    // Verify from just pk, parameters and the public inputs. No use of
    // the signing cache or the secret expansion. Words and paths are fixed.
    Point recover_graph(Hash& h,const Route& route,const Nodes& nodes,int& off)const{
        Point child{};
        for(int layer=p.r-1;layer>=0;layer--){
            unsigned x=route.owners[layer+1];
            unsigned z=x+p.slots(),owner=route.owners[layer];
            const auto& word=words[route.words[layer]];
            const auto* y=nodes.data()+layer*p.m();
            auto addr=[&](int role,int idx,int digit=0){return A(role,route.index,layer,owner,idx,digit);};
            for(int d=p.L;d>=0;d--){
                Bytes<5*width> payload;
                unsigned sz=0;
                auto push=[&](const Point& t){std::memcpy(payload.data()+sz,t.data(),width);sz+=width;};
                for(int k:guards[d]){
                    auto endpoint=chain(h,addr(GUARD,z,k),y[k],p.caps[k]-word[k],p.caps[k]);push(endpoint);
                }
                if(d<p.L){
                    auto a=chain(h,addr(EDGE,z*2+(x&1)),child,0,p.caps[d]);
                    auto b=chain(h,addr(EDGE,z*2+1-(x&1)),y[d],p.caps[d]-word[d],p.caps[d]);
                    push(x&1?b:a);push(x&1?a:b);
                    x>>=1;
                }else if(layer<p.r-1)push(child);
                child=norm(h.h<width>(addr(NODE,z),Span(payload.data(),sz)));
                z>>=1;
            }
        }
        off=p.r*p.m();
        u32 index=route.owners[0]+(1u<<p.u);
        while(index>1){
            auto y=nodes.at(off++);
            child=norm(h.h<width>(A(OWNERS,route.index,0,0,index>>1),index&1?y:child,index&1?child:y));
            index>>=1;
        }
        return child;
    }
    Point climb(Hash& h,u64 i,int tree_id,int height,Point x,const Nodes& nodes,int& off)const{
        for(int j=1;j<=height;j++){
            auto y=nodes.at(off++);
            x=parent(h,j,i>>1,i&1?y:x,i&1?x:y,tree_id);
            i>>=1;
        }
        return x;
    }
    bool verify(Hash& h,const Key& pk,const Vec& msg,const Vec& ctx,const Vec& sig){
        if(sig.size()!=p.wire || msg.size()!=36 || !ctx.empty() || (pk.back()&63))return false;
        P=hf::read<21>(pk.data());root=hf::read<width>(pk.data()+21);
        u64 before=h.p;
        try{
            Reader rd(sig);
            auto salt=rd.take<24>();
            auto cm=rd.take<4>();
            auto d=h.h(A(MESSAGE),root,msg,salt,cm);
            auto r=decode(d);
            auto nodes=unpack(Span(sig.data()+p.header(),sig.size()-p.header()),p.count());
            int off=0;
            Point x=recover_graph(h,r,nodes,off);
            x=climb(h,r.index,1,p.b,x,nodes,off);
            u64 i=r.index>>p.b;
            for(int tier=0;tier<int(p.heights.size());tier++){
                auto cw=rd.take<4>();
                std::vector<uint16_t> digits(p.ots[tier].w.size());
                if(!code(h.h(A(WCODE,i,tier),x,cw),digits,tier))return false;
                // Pair similar public chain lengths. Any unpaired suffix uses the scalar path.
                const auto& caps=p.ots[tier].w;
                std::vector<unsigned> order;
                Nodes ends(digits.size());
                for(unsigned j=0;j<digits.size();j++)order.push_back(j);
                std::sort(order.begin(),order.end(),[&](auto a,auto b){return digits[a]>digits[b];});
                for(unsigned m=0;m<order.size();m+=2){
                    unsigned a=order[m];
                    unsigned start=caps[a]-digits[a];
                    if(m+1==order.size()){
                        ends[a]=chain(h,A(WSTEP,i,tier,a),nodes.at(off+a),start,caps[a]);break;
                    }
                    unsigned b=order[m+1];
                    unsigned skip=caps[b]-digits[b];
                    auto two=walk2<1>(h,Two<40>{A(WSTEP,i,tier,a),A(WSTEP,i,tier,b)},
                                   Pair{nodes.at(off+a),nodes.at(off+b)},digits[b],start,skip);
                    ends[b]=two[1];
                    ends[a]=chain(h,A(WSTEP,i,tier,a),two[0],start+digits[b],caps[a]);
                }
                off+=int(digits.size());
                Vec endpoints;endpoints.reserve(digits.size()*width);
                for(auto& v:ends)append(endpoints,v);
                x=norm(h.h<width>(A(WLEAF,i,tier),endpoints));
                x=climb(h,i,tier+2,p.heights[tier],x,nodes,off);
                i>>=p.heights[tier];
            }
            if(h.p-before!=p.verify)throw std::logic_error("verify work");
            return off==p.count() && x==root;
        }catch(const std::invalid_argument&){return false;}
    }
};
} // namespace gs

