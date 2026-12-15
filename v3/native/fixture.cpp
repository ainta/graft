// Generate local public regression vectors for seeded 40-byte messages.
// Every seed here is public. Do not import private wallet material.
#define GP5_EMBED
#include "lean.cpp"
#include "gs.hpp"
using namespace both;
template<class K,class F> void session(const K& pk,F sign){
    std::cout<<hex(pk)<<std::endl;
    std::string line;
    while(std::getline(std::cin,line)&&!line.empty()){
        Vec msg=unhex(line);
        check(msg.size()==40,"fixture message length");
        auto sig=sign(msg);
        std::cout<<hex(sig)<<std::endl;
    }
}
int main(int argc,char**argv){
    try {
        check(argc>=2,"fixture PROFILE_ID [THREADS] [PUBLIC_TEST_INDEX]");
        unsigned id=std::stoul(argv[1]),nt=argc>2?std::stoul(argv[2]):10;
        u32 j=argc>3?std::stoul(argv[3]):0;
        Hash kg;
        B32 seed=seq<32>(0);
        auto x=be32(j);for(unsigned t=0;t<4;t++)seed[t+28]^=x[t];
        if(id==0||id==1){
            lb::Runner r;
            r.keygen(kg,seed,id==0?20:10,nt);
            session(join(r.P,r.root),[&](const Vec& msg){
                Hash g;unsigned extra=0;
                auto m=exact<40>(msg);
                auto sig=r.sign_full(g,m,1,extra);
                check(r.verify(m,sig),"leanSPHINCS failed to verify");return sig;
            });
        }else{
            gs::Scheme s(gs::profile(id)),v(gs::profile(id));
            s.keygen(kg,seed,nt);
            session(s.pk(),[&](const Vec& msg){
                Hash g;gs::Stats stats;
                auto sig=s.sign(g,msg,{},1,stats);
                check(v.verify(g,s.pk(),msg,{},sig),"GP5 failed to verify");return sig;
            });
        }
        return 0;
    } catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
