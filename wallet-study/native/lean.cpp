// Algorithm-compatible parallel translation of the December 2026 reference.
// Ethereum source and MIT license in ../upstream. Test vectors only.
#include "common.hpp"
#include "lean.hpp"
namespace lb {
using namespace both;
using namespace leanbench;

struct Runner:Benchmark {
    Two<20> leaf2(Hash& g,int layer,u32 tree,u32 first)const{
        Two<40*20> ends;
        auto x=g.xof(40*20,P,address(layer,tree,5,first),S);
        auto y=g.xof(40*20,P,address(layer,tree,5,first+1),S);
        for(int k=0;k<40;k++){
            auto base=Two<42>{join(P,address(layer,tree,0,first,k)),join(P,address(layer,tree,0,first+1,k))};
            auto z=walk2<1>(g,base,Two<20>{hf::read<20>(x.data()+20*k),hf::read<20>(y.data()+20*k)},15);
            for(int j=0;j<2;j++)std::memcpy(ends[j].data()+20*k,z[j].data(),20);
        }
        return {g.h<20>(P,address(layer,tree,1,first),ends[0]),
                g.h<20>(P,address(layer,tree,1,first+1),ends[1])};
    }
    static void merge(Hash& g,const L& P,int layer,u32 tree,int role,u32 leaf,u32 height,
                      u32 addr,const L* values,L* out){
        Two<42> a={join(P,address(layer,tree,role,leaf,height,addr)),
                   join(P,address(layer,tree,role,leaf,height,addr+1))};
        auto z=g.pair<1,20>(join(a,Two<40>{join(values[0],values[1]),join(values[2],values[3])}));
        out[0]=z[0];out[1]=z[1];
    }
    void keygen(Hash& g,const B32& key,int height,unsigned threads){
        check(height==10||height==20,"profile");
        bits=height;S=key;
        Bytes<9> cfg{};cfg[8]=byte(bits);
        auto secret=g.xof(52,tag,cfg,address(0,0,9),S);
        P=hf::read<20>(secret.data());prf=hf::read<32>(secret.data()+20);
        unsigned n=1<<height;
        cache.clear();surrogates.clear();cache.emplace_back(n);
        constexpr unsigned block=128;
        jobs(n/block,threads,g,[&](Hash& q,unsigned j) {
            for(unsigned i=j*block;i<(j+1)*block;i+=2){
                auto z=leaf2(q,2,0,i);
                cache[0][i]=z[0];cache[0][i+1]=z[1];
            }
        });
        for(int k=1;k<=height;k++){
            n/=2;cache.emplace_back(n);
            auto& v=cache[k];auto& w=cache[k-1];
            if(n>1)jobs((n+block-1)/block,threads,g,[&](Hash& q,unsigned j){
                for(unsigned i=j*block;i<std::min(n,(j+1)*block);i+=2)
                    merge(q,P,2,0,2,0,k,i,w.data()+2*i,v.data()+i);
            });
            else v[0]=g.h<20>(P,address(2,0,2,0,k),w[0],w[1]);
        }
        root=cache.back()[0];
        if(bits<20){
            Vec v=g.xof(20*(20-bits),P,address(2,0,8),S);
            for(int i=bits;i<20;i++){
                surrogates.push_back(hf::read<20>(v.data()+20*(i-bits)));
                root=g.h<20>(P,address(2,0,2,0,i+1),root,surrogates.back());
            }
        }
    }
    L fors_parallel(Hash& g,u32 tree,u32 leaf,const B32& d,Vec& sig,unsigned threads)const{
        std::array<std::array<L,11>,17> parts;
        Bytes<17*20> roots;
        jobs(17,threads,g,[&](Hash& q,unsigned k) {
            Tree x(1024);unsigned pick=slot(d,k);
            Vec priv=q.xof(1024*20,P,address(0,tree,6,leaf,0,k<<10),S);
            parts[k][0]=hf::read<20>(priv.data()+pick*20);
            for(u32 i=0;i<1024;i+=2){
                u32 j=(k<<10)+i;
                auto base=Two<42>{join(P,address(0,tree,3,leaf,0,j)),join(P,address(0,tree,3,leaf,0,j+1))};
                auto x2=q.pair<1,20>(join(base,Two<20>{hf::read<20>(priv.data()+i*20),
                                                       hf::read<20>(priv.data()+(i+1)*20)}));
                x[i]=x2[0];x[i+1]=x2[1];
            }
            for(unsigned a=1;a<=10;a++){
                parts[k][a]=x[pick^1u];pick>>=1;
                if(a==10)x[0]=q.h<20>(P,address(0,tree,3,leaf,a,k),x[0],x[1]);
                else for(u32 i=0;i<(1024u>>a);i+=2)
                    merge(q,P,0,tree,3,leaf,a,(k<<(10-a))+i,x.data()+2*i,x.data()+i);
            }
            std::memcpy(roots.data()+k*20,x[0].data(),20);
        });
        for(auto& treepath:parts)for(auto& x:treepath)append(sig,x);
        return g.h<20>(P,address(0,tree,4,leaf),roots);
    }
    void sign_wots(Hash& g,int lay,u32 tree,u32 j,L msg,Vec& sig,unsigned& extra)const{
        U digits{};
        auto block=join(join(P,address(lay,tree,7,j)),msg);
        bool done=false;
        for(u64 c=0;c<(1ULL<<32) && !done;c+=2){
            auto hh=g.pair<1,32>(join(bothof(block),Two<4>{be32(c),be32(c+1)}));
            for(unsigned r=0;r<2;r++){
                int tot=0;
                for(int i=0;i<40;i++)tot+=(digits[i]=(hh[r][i/2]>>(i&1?0:4))&15);
                if(tot==375){extra+=1-r;append(sig,be32(c+r));done=true;break;}
            }
        }
        check(done,"WOTS+C cap");
        auto priv=g.xof(40*20,P,address(lay,tree,5,j),S);
        for(int i=0;i<40;i++){
            auto x=hf::read<20>(priv.data()+20*i);
            for(int k=0;k<digits[i];k++)x=g.h<20>(P,address(lay,tree,0,j,i,k),x);
            append(sig,x);
        }
    }
    Vec sign_full(Hash& g,const U& msg,unsigned threads,unsigned& extra)const{
        Vec sig;sig.reserve(length);
        L R=g.h<20>(prf,P,framing,context,msg);B32 d{};
        for(u64 i=0;;i++){
            check(i<(1ULL<<32),"randomizer cap");
            d=g.h(R,P,root,framing,context,msg);
            if((index(d)>>10)<(1u<<bits))break;
            for(int k=19;k>=0;k--)if(++R[k])break;
        }
        u32 idx=index(d);append(sig,R);
        L child=fors_parallel(g,idx>>5,idx&31,d,sig,threads);
        for(int layer=0;layer<2;layer++){
            u32 tree=idx>>5,k=idx%32;
            sign_wots(g,layer,tree,k,child,sig,extra);
            Tree x(32);
            jobs(16,threads,g,[&](Hash& q,unsigned pair_id){
                auto a=leaf2(q,layer,tree,pair_id*2);
                x[2*pair_id]=a[0];x[2*pair_id+1]=a[1];
            });
            for(int z=1;z<=5;z++){
                append(sig,x[k^1]);k>>=1;
                if(z==5)x[0]=g.h<20>(P,address(layer,tree,2,0,z,0),x[0],x[1]);
                else for(int i=0;i<32>>z;i+=2)
                    merge(g,P,layer,tree,2,0,z,i,x.data()+2*i,x.data()+i);
            }
            idx=tree;child=x[0];
        }
        sign_wots(g,2,0,idx,child,sig,extra);
        for(int z=0;z<bits;z++){append(sig,cache[z][idx^1]);idx>>=1;}
        for(auto& t:surrogates)append(sig,t);
        check(sig.size()==length,"lean wire size");
        return sig;
    }
};
void run(int height,unsigned nt,unsigned st,unsigned n,unsigned rep,const std::string& path){
    Runner r;Hash kg;Timer t;
    r.keygen(kg,seq<32>(0),height,nt);
    double sw=t.elapsed();auto pk=join(r.P,r.root);
    std::cout<<std::setprecision(10)<<"keygen "<<nt<<" "<<sw<<" "<<kg.p<<" "<<kg.calls<<" "
        <<cache_bytes(r.cache)+20*size_t(20-height+1)<<" "<<hex(pk)<<std::endl;
    if(!path.empty())output(path+".pk",pk);
    std::ofstream dataset;
    if(!path.empty())dataset.open(path+".raw",std::ios::binary);
    for(unsigned i=0;i<n;i++){
        U m=exact<40>(sample_msg(i));
        Hash h;unsigned extra=0;
        Timer clock;
        auto sig=r.sign_full(h,m,st,extra);
        double sec=clock.elapsed();
        r.p=r.calls=0;
        Timer probe;
        for(unsigned k=0;k<rep;k++)check(r.verify(m,sig),"lean verify");
        auto verify=probe.elapsed()/rep;
        std::cout<<"sample "<<st<<" "<<i<<" "<<sec<<" "<<h.p<<" "<<h.calls<<" "<<verify<<" "
            <<r.p/rep<<" "<<r.calls/rep<<" "<<sig.size()<<" "<<extra<<std::endl;
        check(r.p==920*rep,"lean verification permutations");
        if(!path.empty()){
            dataset.write(reinterpret_cast<const char*>(pk.data()),pk.size());
            dataset.write(reinterpret_cast<const char*>(m.data()),m.size());
            dataset.write(reinterpret_cast<const char*>(sig.data()),sig.size());
        }
        if(!path.empty()&&!i)output(path+".sig",sig);
    }
}
}
#ifndef GP5_EMBED
int main(int argc,char**argv){
    try{
        hf::check(argc>=6,"lean HEIGHT KEY_THREADS SIGN_THREADS SAMPLES VERIFICATIONS [SAVE]");
        lb::run(std::stoi(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]),std::stoul(argv[4]),std::stoul(argv[5]),
                argc>=7?argv[6]:"");
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}

#endif
