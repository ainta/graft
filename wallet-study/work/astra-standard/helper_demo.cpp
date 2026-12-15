// Fixture exporter, not a private-key interface. Only fixed public test seeds.
#define WALLET_AS_LIBRARY
#include "wallet.cpp"
using namespace trial;
Vec raw_rows(const Layers<Point>& level){
    Vec out;
    for(auto& row:level)for(auto& v:row) append(out,v);
    return out;
}
int main(int argc,char** argv){
    try{
        check(argc==2,"helper_demo id");
        for(auto& c:choices)if(c.p.id==std::stoi(argv[1])){
            check(c.p.id>=196,"choose detached profile");
            auto seed=seq<32>(0);auto m=exact<40>(sample_msg(0));
            const auto base=std::string("build/demo-")+std::to_string(c.p.id);
            Hash device;
            // Device output is complete before generating the public key.
            Part signed_part=Wallet::seed_part(c,device,seed,m);
            Vec response;
            append(response,signed_part.marker);
            append(response,signed_part.salt);
            if(c.p.id<228){append(response,be32(signed_part.cm));append(response,be32(signed_part.cl));append(response,be32(signed_part.ci));}
            append(response,pack(signed_part.body));output(base+".part",response);
            // A separate trusted provisioner computes public data for this branch.
            Wallet maker(c);Hash h;
            auto top=maker.keygen_local(h,seed);
            auto group=maker.branch(signed_part.index);
            auto b=maker.make_block(h,group);
            auto t=raw_rows(top);auto y=raw_rows(b.tree);
            if(!maker.direct())append(y,be32(b.ct));
            append(y,b.ticket);
            check(t.size()==c.topbytes && y.size()==c.blockbytes,"file sizes");
            output(base+".top",t);output(base+".block",y);
            output(base+".msg",m);output(base+".pk",maker.pk());
            std::cout<<c.p.id<<" device "<<response.size()<<" index "<<signed_part.index
              <<" block "<<group<<" public-bytes "<<t.size()<<" "<<y.size()<<" device-work "<<device.p<<"\n";
            return 0;
        }
        throw std::invalid_argument("unknown profile");
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
