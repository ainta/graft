#include "slh.hpp"
using namespace slh;
void kat(const std::string& path,unsigned nt){
    std::ifstream f(path);
    std::string line;
    auto get=[&](){check(bool(std::getline(f,line)),"ACVP input");return unhex(line);};
    for(int tc=0;tc<2;tc++){
        Vec sk=get();
        FIPS a;Hash h;
        a.keygen(h,sk,nt);
        check(std::equal(a.root.begin(),a.root.end(),sk.begin()+48),"key mismatch");
        std::cout<<"ACVP public key "<<hex(a.pk())<<" matched"<<std::endl;
        if(tc==1){
            Vec msg=get(),ctx=get(),want=get();
            auto got=a.sign(h,msg,ctx,nt);
            check(got==want,"ACVP signature");
            check(a.verify(h,a.pk(),msg,ctx,got),"ACVP acceptance");
            got[33]^=1;
            check(!a.verify(h,a.pk(),msg,ctx,got),"ACVP mutation");
            std::cout<<"ACVP deterministic pure signature matched "<<want.size()<<" bytes\n";
        }
    }
}
template<class S> void run(unsigned nt,int single,int multi,int repeat,const std::string& save) {
    S a;
    Hash kg;auto sk=seq<48>(0);
    Timer start;
    a.keygen(kg,sk,nt);
    double dt=start.elapsed();
    auto pk=a.pk();
    std::cout<<std::setprecision(10)<<"keygen "<<nt<<" "<<dt<<" "<<kg.p<<" "<<kg.calls<<" "<<cache_bytes(a.cache)<<" "<<hex(pk)<<std::endl;
    if(!save.empty())output(save+".pk",pk);
    Vec first;
    for(int branch=0;branch<=1;branch++) {
        unsigned threads=branch?nt:1;
        for(int i=0;i<(branch?multi:single);i++){
            auto msg=sample_msg(i);
            Hash h,g;
            Timer timer;
            Vec sig=a.sign(h,msg,{},threads);
            double s=timer.elapsed();
            if(i==0){
                if(!first.empty())check(first==sig,"schedule dependent");
                else {first=sig;if(!save.empty())output(save+".sig",sig);}
            }
            Timer vr;
            for(int j=0;j<repeat;j++)check(S::verify(g,pk,msg,{},sig),"verify");
            double v=vr.elapsed()/repeat;
            std::cout<<"sample "<<threads<<" "<<i<<" "<<s<<" "<<h.p<<" "<<h.calls
                     <<" "<<v<<" "<<g.p/repeat<<" "<<g.calls/repeat<<" "<<sig.size()<<std::endl;
        }
    }
}
int main(int argc,char** argv){
    try{
        check(argc>=4,"slh acvp THREADS vectors.txt | slh [ipd|128s|128f] THREADS SINGLE MULTI REPEAT [SAVE]");
        std::string mode=argv[1];unsigned nt=std::stoul(argv[2]);
        if(mode=="acvp")kat(argv[3],nt);
        else{
            check(argc>=6,"missing arguments");
            int one=std::stoi(argv[3]),batch=std::stoi(argv[4]),rep=std::stoi(argv[5]);
            check(rep>0 && one>=0 && batch>=0,"samples");
            std::string name=argc>6?argv[6]:"";
            if(mode=="128s")run<FIPS>(nt,one,batch,rep,name);
            else if(mode=="128f")run<Fast>(nt,one,batch,rep,name);else if(mode=="ipd")run<IPD>(nt,one,batch,rep,name);
            else check(false,"unknown variant");
        }
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}

