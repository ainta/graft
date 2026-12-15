// Algorithm-compatible parallel translation of the December 2026 reference.
// Ethereum source and MIT license in ../bench/ethereum. Test vectors only.
#include "../../reference/ethereum/common.hpp"
#include "lean.hpp"
namespace lb {
using namespace both;
using namespace leanbench;

struct Runner:Benchmark {
    Two<18> leaf2(Hash& g,int layer,u32 tree,u32 first)const{
        Two<36*18> ends;
        auto x=g.xof(36*18,P,address(layer,tree,5,first),S);
        auto y=g.xof(36*18,P,address(layer,tree,5,first+1),S);
        for(int k=0;k<36;k++){
            auto base=Two<40>{join(P,address(layer,tree,0,first,k)),join(P,address(layer,tree,0,first+1,k))};
            auto z=walk2<1>(g,base,Two<18>{hf::read<18>(x.data()+18*k),hf::read<18>(y.data()+18*k)},15);
            for(int j=0;j<2;j++)std::memcpy(ends[j].data()+18*k,z[j].data(),18);
        }
        return {g.h<18>(P,address(layer,tree,1,first),ends[0]),
                g.h<18>(P,address(layer,tree,1,first+1),ends[1])};
    }
    static void merge(Hash& g,const L& P,int layer,u32 tree,int role,u32 leaf,u32 height,
                      u32 addr,const L* values,L* out){
        Two<40> a={join(P,address(layer,tree,role,leaf,height,addr)),
                   join(P,address(layer,tree,role,leaf,height,addr+1))};
        auto z=g.pair<1,18>(join(a,Two<36>{join(values[0],values[1]),join(values[2],values[3])}));
        out[0]=z[0];out[1]=z[1];
    }
    void keygen(Hash& g,const B32& key,int height,unsigned threads){
        check(height==10||height==18,"profile");
        bits=height;S=key;
        Bytes<7> cfg{};cfg[6]=byte(bits);
        auto secret=g.xof(50,tag,cfg,address(0,0,9),S);
        P=hf::read<18>(secret.data());prf=hf::read<32>(secret.data()+18);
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
            else v[0]=g.h<18>(P,address(2,0,2,0,k),w[0],w[1]);
        }
        root=cache.back()[0];
        if(bits<18){
            Vec v=g.xof(18*(18-bits),P,address(2,0,8),S);
            for(int i=bits;i<18;i++){
                surrogates.push_back(hf::read<18>(v.data()+18*(i-bits)));
                root=g.h<18>(P,address(2,0,2,0,i+1),root,surrogates.back());
            }
        }
    }
    L fors_parallel(Hash& g,u32 tree,u32 leaf,const B32& d,Vec& sig,unsigned threads)const{
        std::array<std::array<L,11>,16> parts;
        Bytes<16*18> roots;
        jobs(16,threads,g,[&](Hash& q,unsigned k) {
            Tree x(1024);unsigned pick=slot(d,k);
            Vec priv=q.xof(1024*18,P,address(0,tree,6,leaf,0,k<<10),S);
            parts[k][0]=hf::read<18>(priv.data()+pick*18);
            for(u32 i=0;i<1024;i+=2){
                u32 j=(k<<10)+i;
                auto base=Two<40>{join(P,address(0,tree,3,leaf,0,j)),join(P,address(0,tree,3,leaf,0,j+1))};
                auto x2=q.pair<1,18>(join(base,Two<18>{hf::read<18>(priv.data()+i*18),
                                                       hf::read<18>(priv.data()+(i+1)*18)}));
                x[i]=x2[0];x[i+1]=x2[1];
            }
            for(unsigned a=1;a<=10;a++){
                parts[k][a]=x[pick^1u];pick>>=1;
                if(a==10)x[0]=q.h<18>(P,address(0,tree,3,leaf,a,k),x[0],x[1]);
                else for(u32 i=0;i<(1024u>>a);i+=2)
                    merge(q,P,0,tree,3,leaf,a,(k<<(10-a))+i,x.data()+2*i,x.data()+i);
            }
            std::memcpy(roots.data()+k*18,x[0].data(),18);
        });
        for(auto& treepath:parts)for(auto& x:treepath)append(sig,x);
        return g.h<18>(P,address(0,tree,4,leaf),roots);
    }
    void sign_wots(Hash& g,int lay,u32 tree,u32 j,L msg,Vec& sig,unsigned& extra)const{
        U digits{};
        auto block=join(join(P,address(lay,tree,7,j)),msg);
        bool done=false;
        for(u64 c=0;c<(1ULL<<32) && !done;c+=2){
            auto hh=g.pair<1,32>(join(bothof(block),Two<4>{be32(c),be32(c+1)}));
            for(unsigned r=0;r<2;r++){
                int tot=0;
                for(int i=0;i<36;i++)tot+=(digits[i]=(hh[r][i/2]>>(i&1?0:4))&15);
                if(tot==340){extra+=1-r;append(sig,be32(c+r));done=true;break;}
            }
        }
        check(done,"WOTS+C cap");
        auto priv=g.xof(36*18,P,address(lay,tree,5,j),S);
        for(int i=0;i<36;i++){
            auto x=hf::read<18>(priv.data()+18*i);
            for(int k=0;k<digits[i];k++)x=g.h<18>(P,address(lay,tree,0,j,i,k),x);
            append(sig,x);
        }
    }
    Vec sign_full(Hash& g,const U& msg,unsigned threads,unsigned& extra)const{
        Vec sig;sig.reserve(length);
        L R=g.h<18>(prf,P,framing,context,msg);B32 d{};
        for(u64 i=0;;i++){
            check(i<(1ULL<<32),"randomizer cap");
            d=g.h(R,P,root,framing,context,msg);
            if((index(d)>>10)<(1u<<bits))break;
            for(int k=17;k>=0;k--)if(++R[k])break;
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
                if(z==5)x[0]=g.h<18>(P,address(layer,tree,2,0,z,0),x[0],x[1]);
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
void run(int height,unsigned nt,unsigned n,unsigned rep,const std::string& path){
    Runner r;Hash kg;Timer t;
    r.keygen(kg,seq<32>(0),height,nt);
    double sw=t.elapsed();auto pk=join(r.P,r.root);
    std::cout<<std::setprecision(10)<<"keygen "<<nt<<" "<<sw<<" "<<kg.p<<" "<<kg.calls<<" "
        <<cache_bytes(r.cache)+18*size_t(18-height+(height==10))<<" "<<hex(pk)<<std::endl;
    if(!path.empty())output(path+".pk",pk);
    for(unsigned i=0;i<n;i++){
        U m=exact<36>(sample_msg(i));
        Hash h;unsigned extra=0;
        Timer clock;
        auto sig=r.sign_full(h,m,nt,extra);
        double sec=clock.elapsed();
        r.p=r.calls=0;
        Timer probe;
        for(unsigned k=0;k<rep;k++)check(r.verify(m,sig),"lean verify");
        auto verify=probe.elapsed()/rep;
        std::cout<<"sample "<<nt<<" "<<i<<" "<<sec<<" "<<h.p<<" "<<h.calls<<" "<<verify<<" "
            <<r.p/rep<<" "<<r.calls/rep<<" "<<sig.size()<<" "<<extra<<std::endl;
        if(!path.empty()&&!i)output(path+".sig",sig);
    }
}
}
int main(int argc,char**argv){
    try{
        hf::check(argc>=5,"lean HEIGHT THREADS SAMPLES VERIFICATIONS [SAVE]");
        lb::run(std::stoi(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]),std::stoul(argv[4]),
                argc>=6?argv[5]:"");
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}

