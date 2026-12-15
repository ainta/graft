#include "gs.hpp"
using namespace gs;
void bench(const Parameters& p,unsigned kgnt,unsigned nt,unsigned samples,unsigned verifies,
           const std::string& file,const B32& seed){
    check(verifies>0,"verify iterations");
    Scheme s(p),v(p);
    Hash kg;
    Timer begin;
    s.keygen(kg,seed,kgnt);
    auto t=begin.elapsed();
    check(kg.p==p.keygen,"keygen work");
    auto pk=s.pk();
    if(!file.empty())output(file+".pk",pk);
    std::cout<<std::setprecision(10)<<"keygen "<<kgnt<<" "<<t<<" "<<kg.p
             <<" "<<kg.calls<<" "<<cache_bytes(s.cache)<<" "<<hex(pk)<<std::endl;
    std::ofstream dataset;
    if(!file.empty())dataset.open(file+".raw",std::ios::binary);
    for(unsigned k=0;k<samples;k++){
        auto m=sample_msg(k);
        Hash h,g;Stats stats;
        Timer T;
        auto sig=s.sign(h,m,{},nt,stats);
        double sw=T.elapsed();
        Timer V;
        for(unsigned i=0;i<verifies;i++)check(v.verify(g,pk,m,{},sig),"signature check failed");
        double vw=V.elapsed()/verifies;
        std::cout<<"sample "<<nt<<" "<<k<<" "<<sw<<" "<<h.p<<" "<<h.calls
               <<" "<<vw<<" "<<g.p/verifies<<" "<<g.calls/verifies<<" "<<sig.size()
               <<" "<<stats.msg<<" "<<stats.wots<<" "<<stats.extra<<std::endl;
        if(!file.empty()){
            dataset.write(reinterpret_cast<const char*>(pk.data()),pk.size());
            dataset.write(reinterpret_cast<const char*>(m.data()),m.size());
            dataset.write(reinterpret_cast<const char*>(sig.data()),sig.size());
        }
        if(!k){
            if(!file.empty())output(file+".sig",sig);
            auto altered=m;altered[7]^=1;
            check(!v.verify(g,pk,altered,{},sig),"accepted different message");
            check(!v.verify(g,pk,m,{0},sig),"accepted different context");
            auto key=pk;key.back()^=1;
            check(!v.verify(g,key,m,{},sig),"accepted bad key");
            for(unsigned q:{0u,9u,23u,27u,31u,32u,51u,p.wire/2,p.wire-17,p.wire-1}){
                sig[q]^=1;
                check(!v.verify(g,pk,m,{},sig),"accepted bad signature");
                sig[q]^=1;
            }
            sig.push_back(0);check(!v.verify(g,pk,m,{},sig),"accepted long signature");
            sig.pop_back();sig.pop_back();
            check(!v.verify(g,pk,m,{},sig),"accepted short signature");
        }
    }
}
Parameters test_config(Parameters q){
    // Self-test at small height. The cutoff in this non-deployable
    // configuration is still a multiple of the reduced space.
    q.id+=128;
    q.a=5;
    q.cache=0;
    for(int k=1;k<=q.a;k++)if((20-k)%stride==0)q.cache+=(1ull<<k)*width;
    int unit=0;for(byte x:q.w)unit+=x;
    unit+=(q.w.size()*width+135)/136+1+(32+q.w.size()*width)/136;
    q.keygen=u64(unit+1)<<5;
    int n=q.count();
    q.wire=32+(n*bits+7)/8;
    q.verify-=profile(q.id-128).a-5;
    auto cost=[&](int depth){
        int need=0,total=0;
        for(int i=depth;i>=1;i--){
            if(i<=20 && (20-i)%stride==0)need=0;
            else if(i==depth)need=unit;else need=2*need+1;
            total+=need;
        }
        return total;
    };
    q.sign_fixed-=cost(profile(q.id-128).a)-cost(q.a);
    return q;
}
void self(unsigned id){
    Parameters p=test_config(profile(id));
    Scheme s(p),v(p);
    Hash h;
    s.keygen(h,seq<32>(0),3);
    check(h.p==p.keygen,"mini KG");
    for(unsigned i=0;i<4;i++){
        Vec m(40,byte(i)),ctx;
        Stats a,b;
        auto x=s.sign(h,m,ctx,1,a);
        auto y=s.sign(h,m,ctx,4,b);
        check(x==y,"parallel mismatch");
        check(v.verify(h,s.pk(),m,ctx,x),"mini verification");
        auto z=unpack(Span(x.data()+32,x.size()-32),p.count());
        auto bytes=pack(z);
        check(std::equal(bytes.begin(),bytes.end(),x.begin()+32),"wire roundtrip");
        if(i==0)std::cout<<"mini "<<id<<" "<<hex(s.pk())<<" "<<hex(x)<<std::endl;
    }
}
int main(int argc,char** argv){
    try{
        check(argc>=3,"gs self ID | gs bench ID KG_THREADS SIGN_THREADS SIGNATURES VERIFY_REPS [SAVE] [SEED] | gs verify ID PK SIG MSG CTX");
        unsigned id=std::stoul(argv[2]);
        std::string mode=argv[1];
        if(mode=="self"){self(id);return 0;}
        if(mode=="verify"){
            check(argc==7,"input files");
            Scheme s(profile(id));Hash h;
            auto pk=exact<19+width>(input(argv[3]));
            auto sig=input(argv[4]),m=input(argv[5]),ctx=input(argv[6]);
            return s.verify(h,pk,m,ctx,sig)?0:2;
        }
        check(mode=="bench" && argc>=7,"benchmark options");
        bench(profile(id),std::stoul(argv[3]),std::stoul(argv[4]),std::stoul(argv[5]),
              std::stoul(argv[6]),argc>=8?argv[7]:"",argc>=9?exact<32>(unhex(argv[8])):seq<32>(0));
        return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
