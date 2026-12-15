// Public test vectors only. Reuse GP5 and the paper's ARM/scalar implementations.
// Not hardened, audited, or intended for deployment.
// Renaming the original program's main disables its implicit return.
// That unused function is never called here.
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#endif
#define main unused_paired_runner
#include "../../native/paired.cpp"
#undef main
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#include <memory>
#include <cstdlib>
#include "fixed_words.hpp"
namespace trial {
using Marker=hf::Bytes<13>;
using namespace gs;
struct Config {
    Parameters p;
    std::array<int,3> h;
    unsigned labels,device,leafcost,opencost,blockbytes,topbytes,fans;
};
#include "choices.inc"

u32 slot(unsigned layer,u32 index) {
    check(layer<3 && index<(1u<<28),"WOTS address bounds");
    return (layer<<28)+index;
}
void path(const Layers<Point>& tree,u32 i,Nodes& out) {
    for(auto& row:tree){
        if(row.size()==1)break;
        out.push_back(row.at((i%row.size())^1u));i>>=1;
    }
}
struct Part {
    Vec salt; Marker marker{}; u32 cm,cl,ci,index; Nodes body;
};
struct Block {
    Layers<Point> tree; u32 ct; Vec ticket;
};
struct Wallet:paired::GP {
    const Config& c;
    explicit Wallet(const Config& config):GP(config.p),c(config){
        check(c.h[0]+c.h[1]+c.h[2]==p.height() && p.b==0,"config");
    }
    Marker marker{};
    #include "dual.inc"
    bool detached()const{return c.p.id>=196;}
    bool direct()const{return c.p.id>=228;}
    void wsign(Hash& h,u32 i,const Point& x,Nodes& out,Stats& stats)const{
        if(!direct()){Scheme::wsign(h,i,x,out,stats);return;}
        Vec digits;
        ranked::table(p).unrank(p,h.h(A(WCODE,i),x),digits);
        stats.wots=0;
        auto starts=h.xof(width*p.w.size(),A(WSEEDS,i),seed);
        for(unsigned k=0;k<digits.size();k++){
            auto y=norm(hf::read<width>(starts.data()+width*k));
            out.push_back(chain(h,A(WSTEP,i,0,k),y,0,p.w[k]-digits[k]));
        }
    }
    void derive(Hash& g,const B32& s){
        if(!detached()){setup(g,s);return;}
        seed=s;auto full=g.h(address(p,{},PREFIX),s);
        P=hf::read<19>(full.data());marker=hf::read<13>(full.data()+19);
    }
    template<size_t N>Route using_marker(Hash& g,const Message& m,const Bytes<N>& salt,Stats& stats)const{
        if constexpr(N==24)if(!detached())return challenge(g,m,salt,stats);
        if(direct()){
            stats.msg=0;
            return decode_pair(g.shake<80>(A(MESSAGE),marker,m,salt));
        }
        const auto head=join(join(join(A(MESSAGE),marker),m),salt);
        for(u64 k=0;k<cap;k+=2){
            auto y=g.pair<1,32>(join(bothof(head),Two<4>{be32(u32(k)),be32(u32(k+1))}));
            for(int j=0;j<2;j++)if(y[j]<p.limit){
                stats.msg=u32(k+j);stats.extra+=1-j;return decode(y[j]);
            }
        }
        throw std::runtime_error("route exhaustion");
    }
    // Leaves and parents have global indices. WOTS uses a layer tag in
    // index bits 28..29, while role 24 puts the layer in the layer field.
    Layers<Point> subtree(Hash& g,int layer,u32 first,unsigned nt=1)const{
        int height=c.h.at(layer); unsigned n=1u<<height;
        check(!(first&(n-1)),"tree alignment");
        u64 base=g.p;
        Layers<Point> tree(height+1);
        tree[0].resize(n);
        auto leafpair=[&](Hash& h,unsigned i){
            auto x=keys(h,slot(layer,first+i));
            tree[0][i]=x[0];tree[0][i+1]=x[1];
        };
        jobs(n/2,nt,g,[&](Hash& h,unsigned j){leafpair(h,2*j);});
        for(int k=1;k<=height;++k){
            n>>=1;
            auto& old=tree[k-1];auto& now=tree[k];now.resize(n);
            for(unsigned i=0;i<n;i++){
                now[i]=parent(g,k,(first>>k)+i,old[2*i],old[2*i+1],3+layer);
            }
        }
        check(g.p-base==((u64(c.leafcost+1)<<height)-1),"subtree cost");
        return tree;
    }
    Layers<Point> keygen_local(Hash& g,const B32& s,unsigned nt=1){
        auto base=g.p;derive(g,s);
        auto tree=subtree(g,2,0,nt);
        root=tree.back()[0];
        if(detached())root=norm(g.h<21>(A(25),marker,root));
        check(g.p-base==p.keygen && cache_bytes(tree)==c.topbytes,"keygen cost");
        tree.pop_back();
        return tree;
    }
    unsigned branch(u32 i)const{return i>>(c.h[0]+c.h[1]);}
    // Detached profiles use the seed and the message only.
    // No external input selects a root for any WOTS call.
    Part sign_inner(Hash& g,const Message& m)const{
        auto base=g.p;
        Part z;z.marker=marker; Stats stats;
        z.salt=g.xof(p.id>=204?26:24,A(SALT),seed,m);
        auto r=p.id>=204?using_marker(g,m,exact<26>(z.salt),stats):using_marker(g,m,exact<24>(z.salt),stats);
        z.cm=stats.msg;z.index=r.index;
        auto child=fan_forest(g,r,z.body,[&](const Route& branch,Nodes& out){ return forest(g,branch,out,1); });
        wsign(g,slot(0,z.index),child,z.body,stats);z.cl=stats.wots;
        u32 i=z.index>>c.h[0];
        auto tree=subtree(g,0,i<<c.h[0]);
        path(tree,z.index,z.body);
        wsign(g,slot(1,i),tree.back()[0],z.body,stats);z.ci=stats.wots;
        check(z.body.size()==c.device,"device label count");
        check(g.p-base+unsigned(detached())==p.sign_fixed+3+u64(z.cm)+z.cl+z.ci+stats.extra,"device cost");
        return z;
    }
    // No cache or public key enters this call. The caller passes the seed
    // and 40-byte message to a new object with an empty root field.
    static Part seed_part(const Config& c,Hash& g,const B32& key,const Message& m){
        Wallet device(c);check(device.detached(),"expects detached profile");
        device.derive(g,key);check(device.root==Point{},"root dependence");
        return device.sign_inner(g,m);
    }
    Block make_block(Hash& g,unsigned j,unsigned nt=1)const{
        auto base=g.p;
        check(j<(1u<<c.h[2]),"block bound");
        Block block;
        block.tree=subtree(g,1,j<<c.h[1],nt);
        Stats stats;Nodes value;
        wsign(g,slot(2,j),block.tree.back()[0],value,stats);
        block.ct=stats.wots;block.ticket=pack(value);
        check(g.p-base==(u64(c.leafcost+1)<<c.h[1])+c.opencost+u64(stats.wots)+stats.extra,"block cost");
        check(cache_bytes(block.tree)+(direct()?0:4)+block.ticket.size()==c.blockbytes,"block bytes");
        block.tree.pop_back();
        return block;
    }
    bool verify_local(Hash& g,const Key& pk,const Vec& msg,const Vec& sig,bool simd){
        if(msg.size()!=40 || sig.size()!=p.wire || (pk.back()&63))return false;
        P=hf::read<19>(pk.data());root=hf::read<width>(pk.data()+19);
        u64 before=g.p;
        try{
            Reader rd(sig);
            const size_t saltbytes=p.id>=204?26:24;
            Span salt(sig.data(),saltbytes);rd.offset+=saltbytes;
            Bytes<4> cm{};std::array<Bytes<4>,3> cw{};
            if(!direct()){
                cm=rd.take<4>();
                for(auto& item:cw)item=rd.take<4>();
            }
            if(detached())marker=rd.take<13>();
            auto req=direct()?decode_pair(g.shake<80>(A(MESSAGE),marker,msg,salt)):
                decode(detached()?g.h(A(MESSAGE),marker,msg,salt,cm):g.h(A(MESSAGE),root,msg,salt,cm));
            auto nodes=unpack(Span(sig.data()+rd.offset,sig.size()-rd.offset),c.labels);
            int off=0;u32 i=req.index;
            Point x=recover_fan(g,req,nodes,off,simd);
            for(int layer=0;layer<3;++layer){
                u32 adr=slot(layer,i);
                Vec d(p.w.size());
                if(direct())ranked::table(p).unrank(p,g.h(A(WCODE,adr),x),d);
                else if(!code(g.h(A(WCODE,adr),x,cw[layer]),d))return false;
                q.n=0;int start=off;
                for(unsigned j=0;j<d.size();j++){
                    auto& n=nodes.at(off++);
                    auto addr=A(WSTEP,adr,0,j);
                    if(simd)q.push(addr,n,p.w[j]-d[j],p.w[j]);
                    else n=chain(g,addr,n,p.w[j]-d[j],p.w[j]);
                }
                if(simd)q.run(g);
                x=norm(g.h<21>(A(WLEAF,adr),Span(reinterpret_cast<const byte*>(nodes.data()+start),width*d.size())));
                x=climb(g,i,3+layer,c.h[layer],x,nodes,off);
                i>>=c.h[layer];
            }
            if(detached())x=norm(g.h<21>(A(25),marker,x));
            check(g.p-before==p.verify && unsigned(off)==c.labels && i==0,"verification cost");
            return x==root;
        }catch(const std::invalid_argument&){return false;}
    }
};
// Host-side operation, accepts no secret or hash oracle.
Vec assemble(const Config& c,const Part& z,const Block& block,const Layers<Point>& top){
    Nodes out=z.body;
    auto i=z.index>>c.h[0];
    path(block.tree,i,out);
    auto proof=unpack(block.ticket,c.p.w.size());
    out.insert(out.end(),proof.begin(),proof.end());
    path(top,i>>c.h[1],out);
    check(out.size()==c.labels,"output labels");
    Vec sig;sig.reserve(c.p.wire);
    append(sig,z.salt);
    if(c.p.id<228){
        append(sig,be32(z.cm));append(sig,be32(z.cl));append(sig,be32(z.ci));append(sig,be32(block.ct));
    }
    if(c.p.id>=196)append(sig,z.marker);
    append(sig,pack(out));
    check(sig.size()==c.p.wire,"output bytes");
    return sig;
}
void negatives(Wallet& v,const Key& pk,const Vec& msg,const Vec& sig,const Part& in,const Block& b,const Layers<Point>& top){
    Hash h;
    for(bool pair:{false,true}){
        auto verify=[&](const Key& k,const Vec& m,const Vec& s){return v.verify_local(h,k,m,s,pair);};
        auto k=pk;
        for(auto j:{0,18,20,39}){k[j]^=1; check(!verify(k,msg,sig),"key alteration");k[j]^=1;}
        Vec m=msg;
        for(auto j:{0,11,39}){m[j]^=1; check(!verify(pk,m,sig),"message alteration");m[j]^=1;}
        m.push_back(0);check(!verify(pk,m,sig),"long message");
        Vec s=sig;
        for(unsigned j:{0u,23u,24u,27u,28u,31u,32u,35u,36u,39u,40u,52u,53u,80u,310u,1200u,2600u,3700u,4111u,4600u,unsigned(s.size()-1)}){
            s[j]^=1;check(!verify(pk,msg,s),"signature alteration");s[j]^=1;
        }
        s.push_back(0);check(!verify(pk,msg,s),"long sig");
        s.pop_back();s.pop_back();check(!verify(pk,msg,s),"short sig");
        Block fake=b;
        fake.ticket[7]^=1;check(!verify(pk,msg,assemble(v.c,in,fake,top)),"ticket alteration");
        fake=b;
        fake.tree[0].at(((in.index>>v.c.h[0])^1)%fake.tree[0].size())[5]^=1;
        check(!verify(pk,msg,assemble(v.c,in,fake,top)),"middle path alteration");
        auto t=top;
        t[0][v.branch(in.index)^1][5]^=1;
        check(!verify(pk,msg,assemble(v.c,in,b,t)),"top path alteration");
    }
}
void test(const Config& c,unsigned n,unsigned nt,bool all,unsigned rep,const std::string& stem,unsigned offset){
    auto seed=seq<32>(offset);
    Wallet s(c),v(c);
    Hash keyhash;
    Timer start;
    auto top=s.keygen_local(keyhash,seed,nt);
    double keysec=start.elapsed();
    auto pk=s.pk();
    std::cout<<std::setprecision(11)<<"key "<<c.p.id<<" "<<nt<<" "<<keyhash.p<<" "<<keysec<<" "<<hex(pk)<<" "<<GS_SIMD<<std::endl;
    auto count=1u<<c.h[2]; std::vector<Block> cache(count);
    if(all){
        Timer alltime;Hash h;
        jobs(count,nt,h,[&](Hash& g,unsigned j){cache[j]=s.make_block(g,j);});
        double sec=alltime.elapsed();
        std::cout<<"build "<<count<<" "<<h.p<<" "<<sec<<" "<<c.p.cache<<std::endl;
    }
    std::ofstream file;
    if(stem!="-")file.open(stem+".raw",std::ios::binary);
    for(unsigned z=0;z<n;z++){
        auto msg=sample_msg(z);
        auto m=exact<40>(msg);
        Hash h,gen;
        unsigned j;
        Timer stamp;
        Part in=s.detached()?Wallet::seed_part(c,h,seed,m):s.sign_inner(h,m);
        double dev=stamp.elapsed();
        j=s.branch(in.index);
        bool miss=cache[j].tree.empty();
        Timer wait;
        if(miss)cache[j]=s.make_block(gen,j,nt);
        double fill=wait.elapsed();
        Timer finish;
        auto sig=assemble(c,in,cache[j],top);
        double host=finish.elapsed();
        Hash g;
        double vs[2];
        for(int k:{0,1}){
            int paired=(k+z)%2;
            Timer vt;
            for(unsigned t=0;t<rep;t++)check(v.verify_local(g,pk,msg,sig,paired),"verification rejected valid");
            vs[paired]=vt.elapsed()/rep;
        }
        check(g.p==2ull*c.p.verify*rep,"verification count");
        if(z==0 || z==n-1){
            Wallet restored(c);
            Hash cold;
            auto t=restored.keygen_local(cold,seed);
            auto a=restored.sign_inner(cold,m);
            auto b=restored.make_block(cold,restored.branch(a.index));
            auto identical=assemble(c,a,b,t);
            check(identical==sig && pk==restored.pk(),"seed restoration");
            negatives(v,pk,msg,sig,in,cache[j],top);
            if(z==0)std::cout<<"restore "<<cold.p<<" "<<sig.size()<<" "<<c.p.verify<<" "<<hex(Hash{}.h(sig))<<std::endl;
        }
        if(stem!="-"){
            file.write(reinterpret_cast<const char*>(pk.data()),40);
            file.write(reinterpret_cast<const char*>(msg.data()),40);
            file.write(reinterpret_cast<const char*>(sig.data()),sig.size());
            check(bool(file),"cannot write vectors");
        }
        std::cout<<"sample "<<z<<" "<<in.index<<" "<<j<<" "<<h.p<<" "<<dev<<" "<<host<<" "<<int(miss)<<" "<<gen.p
                 <<" "<<fill<<" "<<vs[0]<<" "<<vs[1]<<" "<<in.cm<<" "<<in.cl<<" "<<in.ci<<" "<<cache[j].ct<<"\n";
    }
    std::cout<<"complete "<<n<<std::endl;
}
} // namespace trial
#ifndef WALLET_AS_LIBRARY
int main(int argc,char** argv) {
    try{
        hf::check(argc==8,"wallet id n nt all rep stem offset");
        for(auto& c:trial::choices)if(c.p.id==std::stoi(argv[1])){
            trial::test(c,std::stoul(argv[2]),std::stoul(argv[3]),std::stoi(argv[4])!=0,std::stoul(argv[5]),argv[6],std::stoul(argv[7]));
            return 0;
        }
        throw std::invalid_argument("unknown config");
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}

#endif
