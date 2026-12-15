// Create fixtures from public test messages. The signed requests are ordinary,
// distinct messages under a known sequential test seed, not real credentials.
// The first pair using adjacent middle leaves demonstrates public path reuse.
#define WALLET_AS_LIBRARY
#include "wallet.cpp"
#include <map>
using namespace trial;
struct Seen{unsigned ordinal,leaf;};
void run(const Config& c){
    Wallet signer(c);Hash g;
    auto key=seq<32>(0);
    auto top=signer.keygen_local(g,key,8);
    std::map<unsigned,Seen> history;
    for(unsigned t=0;t<5000;t++){
        auto m=exact<40>(sample_msg(t));
        auto rho=g.shake<26>(signer.A(SALT),key,m);
        Stats st;auto r=signer.using_marker(g,m,rho,st);
        unsigned leaf=r.index>>c.h[0];
        auto p=history.emplace(leaf>>1,Seen{t,leaf});
        if(p.second || p.first->second.leaf==leaf)continue;
        check(p.first->second.leaf==(leaf^1u),"expected adjacent leaves");
        auto block=signer.make_block(g,signer.branch(r.index),8);
        auto base="build/history-"+std::to_string(c.p.id);
        output(base+".pk",signer.pk());
        for(int j:{0,1}){
            unsigned n=j?t:p.first->second.ordinal;
            auto msg=exact<40>(sample_msg(n));
            auto part=Wallet::seed_part(c,g,key,msg);
            auto sig=assemble(c,part,block,top);
            auto stem=base+"-"+std::to_string(j);
            output(stem+".msg",msg);output(stem+".sig",sig);
            Vec reply;append(reply,part.marker);append(reply,part.salt);
            if(!signer.direct()){
                append(reply,be32(part.cm));append(reply,be32(part.cl));append(reply,be32(part.ci));
            }
            append(reply,pack(part.body));output(stem+".reply",reply);
            std::cout<<"fixture "<<c.p.id<<" "<<j<<" ordinal "<<n<<" graph "<<part.index<<" middle "<<(part.index>>c.h[0])<<"\n";
        }
        return;
    }
    throw std::runtime_error("test set did not have adjacent middle leaves");
}
int main(int argc,char** argv){
    try{
        for(int i=1;i<argc;i++){
            bool found=false;
            for(auto& c:choices)if(c.p.id==std::stoi(argv[i])){run(c);found=true;break;}
            check(found,"unknown test profile");
        }
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
