// Paired verification on a single message with the same Keccak implementation
// for both designs. The serial checkers are the comparison within each pair.
// The leanSPHINCS routines follow the pinned Python verifier, see LICENSE-MIT.
#include "gs.hpp"
#include "lean.hpp"
#include <algorithm>
#include <numeric>
#include <random>

namespace paired {
using namespace both;
using Key=Bytes<40>;
struct Record {Key pk; Key msg; Vec sig; Vec m;};

// Run independent chains two at a time. All addresses end in a step byte.
// A nearly finished queue falls back to one lane. Never pad a call count.
template<unsigned A,unsigned N>
struct Queue {
    struct Item {Bytes<A> addr; Bytes<N>* node; byte end;};
    // Verifier-owned aligned scratch. The largest graph here discloses
    // at most 96 nonempty suffixes. WOTS uses at most 67. Keep room for
    // extra jobs and avoid two large nested allocations per check.
    static constexpr unsigned capacity=112;
    alignas(128) Item list[capacity]; unsigned n=0;
    void push(Bytes<A> a,Bytes<N>& x,int from,int to){
        if(from==to)return;
        check(n<capacity&&0<=from&&from<to&&to<256,"chain bounds");
        a[A-1]=byte(from);
        list[n++]={a,&x,byte(to)};
    }
    static Bytes<N> clip(Bytes<N> v){
        if constexpr(N==21)v[20]&=192;
        return v;
    }
    void run(Hash& g){
        if(!n)return;
        unsigned i=0,j=1,k=2;
        while(i<n&&j<n){
            auto& a=list[i];auto& b=list[j];
            Two<A+N> data{join(a.addr,*a.node),join(b.addr,*b.node)};
            auto p=g.pair<1,N>(data);
            *a.node=clip(p[0]);*b.node=clip(p[1]);
            if(++a.addr.back()==a.end)i=k++;
            if(++b.addr.back()==b.end)j=k++;
        }
        i=std::min(i,j);
        if(i<n){
            auto& a=list[i];
            do{*a.node=clip(g.h<N>(a.addr,*a.node));}while(++a.addr.back()<a.end);
        }
    }
};

struct GP : gs::Scheme {
    Queue<32,21> q;
    using gs::Scheme::Scheme;
    // First compute every disclosed sibling edge and guard. Their chain
    // suffixes depend only on the challenge. Then reconstruct the spine.
    gs::Point recover(Hash& h,const gs::Route& r,gs::Nodes& nodes,int& off) {
        using namespace gs;
        q.n=0;
        for(int l=0;l<p.r;l++){
            int leaf=p.slots()+r.owners[l+1],owner=r.owners[l];
            auto& w=words[r.words[l]];
            for(int j=0;j<p.m();j++){
                if(!w[j])continue;
                bool edge=j<p.L;
                int heap=edge?((leaf>>(p.L-1-j))^1):leaf;
                q.push(A(edge?EDGE:GUARD,r.index,l,owner,heap,edge?0:j),
                    nodes[l*p.m()+j],p.caps[j]-w[j],p.caps[j]);
            }
        }
        q.run(h);
        Point t{};
        for(int l=p.r-1;l>=0;l--){
            unsigned v=r.owners[l+1]+p.slots();
            unsigned owner=r.owners[l];
            auto* y=nodes.data()+p.m()*l;
            Bytes<84> payload;int bytes=0;
            for(int j=p.L;j<p.m();j++,bytes+=width)
                std::memcpy(payload.data()+bytes,y[j].data(),width);
            if(l+1<p.r){std::memcpy(payload.data()+bytes,t.data(),width);bytes+=width;}
            t=norm(h.h<21>(A(NODE,r.index,l,owner,v),Span(payload.data(),bytes)));
            for(int j=p.L-1;j>=0;j--){
                auto x=chain(h,A(EDGE,r.index,l,owner,v),t,0,p.caps[j]);
                t=norm(h.h<21>(A(NODE,r.index,l,owner,v>>1),v&1?y[j]:x,v&1?x:y[j]));
                v>>=1;
            }
        }
        off=p.r*p.m();
        for(int k=r.owners.front()+(1u<<p.u);k>1;k>>=1){
            auto y=nodes[off++];
            t=norm(h.h<21>(A(OWNERS,r.index,0,0,k>>1),k&1?y:t,k&1?t:y));
        }
        return t;
    }
    bool paired(Hash& h,const Record& rec){
        using namespace gs;
        if(rec.sig.size()!=p.wire || (rec.pk.back()&63))return false;
        P=hf::read<19>(rec.pk.data());root=hf::read<width>(rec.pk.data()+19);
        try{
            Reader r(rec.sig);
            auto salt=r.take<24>();auto cm=r.take<4>();auto cw=r.take<4>();
            auto req=decode(h.h(A(MESSAGE),root,rec.msg,salt,cm));
            auto nodes=unpack(Span(rec.sig.data()+32,rec.sig.size()-32),p.count());
            int off=0;
            Point t=recover(h,req,nodes,off);
            t=climb(h,req.index,1,p.b,t,nodes,off);
            u32 i=req.index>>p.b;
            Vec d(p.w.size());
            if(!code(h.h(A(WCODE,i),t,cw),d))return false;
            q.n=0;int start=off;
            for(unsigned j=0;j<d.size();j++)
                q.push(A(WSTEP,i,0,j),nodes[off++],p.w[j]-d[j],p.w[j]);
            q.run(h);
            static_assert(sizeof(Point)==width);
            t=norm(h.h<21>(A(WLEAF,i),Span(reinterpret_cast<const byte*>(nodes.data()+start),width*d.size())));
            t=climb(h,i,0,p.a,t,nodes,off);
            return t==root && off==p.count();
        }catch(const std::invalid_argument&){return false;}
    }
    bool run(const Record& r,bool use,u64& calls){
        Hash h;bool ok=use?paired(h,r):verify(h,r.pk,r.m,{},r.sig);
        calls+=h.p;return ok;
    }
};


struct SP : leanbench::Benchmark {
    Queue<42,20> q;
    bool paired(Hash& g,const Record& rec){
        using namespace leanbench;
        if(rec.sig.size()!=length)return false;
        auto s=rec.sig.data();
        auto take=[&](){auto x=hf::read<20>(s);s+=20;return x;};
        B32 d=g.h(take(),P,root,framing,context,rec.msg);
        u32 idx=index(d),tree=idx>>5,leaf=idx&31;
        Bytes<340> roots;
        // Adjacent FORS trees have independent paths of the same depth.
        for(int k=0;k<16;k+=2){
            auto u=s;auto v=s+220;s+=440;
            u32 i=(k<<10)+slot(d,k),j=((k+1)<<10)+slot(d,k+1);
            auto inputs=[&](int z){
                return Two<42>{join(P,address(0,tree,3,leaf,z,i)),join(P,address(0,tree,3,leaf,z,j))};
            };
            auto x=g.pair<1,20>(join(inputs(0),Two<20>{hf::read<20>(u),hf::read<20>(v)}));
            for(int z=1;z<=10;z++){
                auto a=hf::read<20>(u+20*z),b=hf::read<20>(v+20*z);
                Two<40> vals{i&1?join(a,x[0]):join(x[0],a),j&1?join(b,x[1]):join(x[1],b)};
                i>>=1;j>>=1;
                x=g.pair<1,20>(join(inputs(z),vals));
            }
            std::memcpy(roots.data()+20*k,x[0].data(),20);
            std::memcpy(roots.data()+20*(k+1),x[1].data(),20);
        }
        auto parent=[&](const Addr& a,const L& x,u32 j){
            auto y=take();
            return j&1?g.h<20>(P,a,y,x):g.h<20>(P,a,x,y);
        };
        u32 j=(16<<10)+slot(d,16);
        auto t=g.h<20>(P,address(0,tree,3,leaf,0,j),take());
        for(int z=1;z<=10;z++,j>>=1)t=parent(address(0,tree,3,leaf,z,j>>1),t,j);
        std::memcpy(roots.data()+320,t.data(),20);
        t=g.h<20>(P,address(0,tree,4,leaf),roots);
        for(int l=0;l<3;l++){
            int height=l==2?20:5;
            tree=idx>>height;leaf=idx%(1u<<height);
            auto r=g.h(P,address(l,tree,7,leaf),t,hf::read<4>(s));s+=4;
            unsigned sum=0;
            std::array<L,40> y;
            q.n=0;
            for(int k=0;k<40;k++){
                unsigned w=(r[k/2]>>(k&1?0:4))&15;
                sum+=w;y[k]=take();
                q.push(join(P,address(l,tree,0,leaf,k)),y[k],w,15);
            }
            if(sum!=375)return false;
            q.run(g);
            static_assert(sizeof(y)==800);
            t=g.h<20>(P,address(l,tree,1,leaf),Span(reinterpret_cast<const byte*>(y.data()),800));
            for(int z=1;z<=height;z++,leaf>>=1)t=parent(address(l,tree,2,0,z,leaf>>1),t,leaf);
            idx=tree;
        }
        return t==root && s==rec.sig.data()+length;
    }
    bool run(const Record& rec,bool use,u64& count){
        P=hf::read<20>(rec.pk.data());root=hf::read<20>(rec.pk.data()+20);
        p=calls=0;Hash g;
        bool ok=use?paired(g,rec):verify(rec.msg,rec.sig);
        count+=use?g.p:p;
        return ok;
    }
};

std::vector<Record> records(std::string path,size_t length){
    std::vector<Record> out;
    auto raw=input(path);check(raw.size()%(length+80)==0,"input shape");
    for(size_t i=0;i<raw.size();i+=length+80){
        auto q=raw.data()+i;
        out.push_back({hf::read<40>(q),hf::read<40>(q+40),Vec(q+80,q+80+length),Vec(q+40,q+80)});
    }
    return out;
}
template<class Verifier>
void timings(Verifier& v,int id,int round,const std::vector<Record>& batch,int count,int rep){
    for(auto& rec:batch){
        for(bool use:{false,true}){
            u64 t=0;
            check(v.run(rec,use,t)&&t==u64(count),"verification or number of permutations");
            Record q=rec;
            q.pk[2]^=1;check(!v.run(q,use,t),"key check");q.pk[2]^=1;
            q.m[1]^=1;q.msg[1]^=1;check(!v.run(q,use,t),"message check");q.m[1]^=1;q.msg[1]^=1;
            for(size_t i:{size_t(0),q.sig.size()/2,q.sig.size()-1}){
                q.sig[i]^=1;check(!v.run(q,use,t),"signature check");q.sig[i]^=1;
            }
            q.sig.pop_back();check(!v.run(q,use,t),"length check");
        }
    }
    for(unsigned k=0;k<batch.size();k++){
        auto& r=batch[k];
        for(int z=0;z<2;z++){
            bool use=(round+k+id+z)&1;
            u64 total=0;
            Timer clock;
            for(int j=0;j<rep;j++)check(v.run(r,use,total),"verification");
            double sec=clock.elapsed();
            check(total==u64(count)*rep,"permutation consistency");
            std::cout<<round<<","<<id<<","<<k<<","<<int(use)<<","<<z<<","<<rep<<","<<count<<","<<std::setprecision(11)<<1e6*sec/rep<<"\n";
        }
    }
}
} // namespace paired
int main(int argc,char** argv){
    using namespace paired;
    if(argc!=5){std::cerr<<"paired DATA_DIRECTORY ROUNDS CHECKS_PER_SAMPLE PROFILE_FILE\n";return 1;}
    int nr=std::stoi(argv[2]),rep=std::stoi(argv[3]);
    std::ifstream f(argv[4]);std::vector<int> ids;
    int n;while(f>>n)ids.push_back(n);
    check(nr>0&&rep>0&&!ids.empty(),"inputs");
    std::cout<<"round,profile,sample,paired,position,repetitions,permutations,microseconds\n";
    for(int r=0;r<nr;r++){
        std::rotate(ids.begin(),ids.begin()+((r==0?0:5)%ids.size()),ids.end());
        for(int id:ids){
            auto data=std::string(argv[1])+"/p"+std::to_string(id)+".raw";
            if(id<2){
                SP v;timings(v,id,r,records(data,leanbench::length),920,rep);
            }else{
                GP v(gs::profile(id));timings(v,id,r,records(data,v.p.wire),v.p.verify,rep);
            }
        }
    }
}
