// Low-working-memory cold signer. Public test seeds only.
// Merkle paths are found with a stack. The guard XOF is never materialised.
// This experiment reduces specific buffers. It does not bound total RAM.
#define WALLET_AS_LIBRARY
#include "wallet.cpp"
namespace trial {
struct Stream : Wallet {
    using Wallet::Wallet;
    // Based on Scheme::owner_pair from ../../native/gs.hpp. The SHAKE
    // pointer covers two owners only. Restrict L=4 and allocate 32 slots.
    void owner_stream(Hash& h,Graph& g,int layer,unsigned first,const Route& route,Nodes& points)const{
        const unsigned t=p.slots(),slot=route.owners[layer+1];
        const auto& word=words[route.words[layer]];
        int choice=g.index==route.index && route.owners[layer]/2==first/2?int(route.owners[layer]&1u):-1;
        std::array<Pair,32> tree;
        const byte* start=g.starts.data();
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
    Point small_forest(Hash& h,const Route& route,Nodes& points)const{
        check(p.L==4 && p.b==0 && owner_stride>=16 && owner_stride<=48,"stream graph shape");
        Graph g;g.index=route.index;
        g.starts.resize(2*owner_stride*width);
        Sponge xof(h.p);xof.add(A(STARTS,g.index));xof.add(seed);
        byte ignored=0;
        xof.finish(31,&ignored,0);h.calls++;
        unsigned used=0;
        size_t total=0;
        auto take=[&](){
            size_t done=0;
            while(done<g.starts.size()){
                if(used==136){xof.step();used=0;}
                size_t n=std::min(g.starts.size()-done,size_t(136-used));
                std::memcpy(g.starts.data()+done,reinterpret_cast<byte*>(xof.a)+used,n);
                done+=n;used+=n;total+=n;
            }
        };
        points.resize(p.r*p.m());
        for(int j=p.r-1;j>=0;j--){
            unsigned num=p.owners(j);g.now.resize(num);
            for(unsigned k=0;k<num;k+=2){
                check(total==width*(layer_base[j]+k*owner_stride),"guard stream order");
                take();owner_stream(h,g,j,k,route,points);
            }
            g.prev.swap(g.now);
        }
        check(total==width*p.guards,"guard stream size");
        auto& y=g.prev;
        u32 z=route.owners[0];
        for(unsigned n=y.size();n>=2;n/=2){
            points.push_back(y[z^1u]);
            for(unsigned j=0;j<n/2;j++)y[j]=norm(h.h<width>(A(OWNERS,g.index,0,0,n/2+j),y[2*j],y[2*j+1]));
            z>>=1;
        }
        return y[0];
    }
    Point small_tree(Hash& h,unsigned layer,u32 target,Nodes& output)const{
        u64 base=h.p;
        unsigned height=c.h.at(layer);
        check(height<24 && height>0,"stack height");
        u32 n=1u<<height;
        u32 first=target&~(n-1);
        Nodes stack(height);
        unsigned start=output.size(),mask=0;
        output.resize(start+height);
        for(unsigned pair=first;pair<first+n;pair+=2){
            auto pts=keys(h,slot(layer,pair));
            for(unsigned which=0;which<2;which++){
                Point x=pts[which];
                u32 i=pair+which;
                for(unsigned z=0;;z++){
                    if(z==height){
                        check(mask==n-1 && pair+which==first+n-1,"sibling count");
                        check(h.p-base==((u64(c.leafcost+1)<<height)-1),"stack tree work");
                        return x;
                    }
                    if(i==((target>>z)^1u)){
                        check(!(mask&(1u<<z)),"duplicate path position");
                        output[start+z]=x;mask|=1u<<z;
                    }
                    if(!(i&1u)){stack[z]=x;break;}
                    i>>=1;
                    x=parent(h,z+1,i,stack[z],x,3+layer);
                }
            }
        }
        throw std::runtime_error("missing root");
    }
    Vec cold(Hash& h,const B32& seed0,const Message& msg){
        check(p.id>=204,"26 byte salts");
        u64 base=h.p;
        derive(h,seed0);
        Stats info;
        Vec head=h.xof(26,A(SALT),seed0,msg);
        auto route=using_marker(h,msg,exact<26>(head),info);
        if(!direct())append(head,be32(info.msg));
        Nodes out;out.reserve(c.labels);
        auto x=fan_forest(h,route,out,[&](const Route& req,Nodes& sub){return small_forest(h,req,sub);});
        u32 i=route.index;
        u64 counters=info.msg;
        for(unsigned z=0;z<3;z++){
            wsign(h,slot(z,i),x,out,info);if(!direct())append(head,be32(info.wots));counters+=info.wots;
            x=small_tree(h,z,i,out);
            i>>=c.h[z];
        }
        root=norm(h.h<21>(A(25),marker,x));
        check(!i && out.size()==c.labels,"signature shape");
        append(head,marker);append(head,pack(out));
        check(head.size()==p.wire,"wire bytes");
        auto middle=(u64(c.leafcost+1)<<c.h[1])-1;
        check(h.p-base==p.keygen-1+p.sign_fixed+middle+c.opencost+4+counters+info.extra,"cold calls");
        return head;
    }
};
void stream_check(const Config& c,unsigned count){
    unsigned n=0;std::vector<double> times;
    for(unsigned offset:{0,37,93}){
        const auto seed0=seq<32>(offset);
        auto stem=std::string("build/")+std::to_string(c.p.id)+(offset?"-"+std::to_string(offset):"");
        std::ifstream in(stem+".raw",std::ios::binary);
        check(bool(in),"need highbench.sh vectors");
        for(unsigned m=0;m<count;m++){
            auto msg=exact<40>(sample_msg(m));
            Vec expected(c.p.wire);
            Key pk{};Message original{};
            in.read(reinterpret_cast<char*>(pk.data()),pk.size());
            in.read(reinterpret_cast<char*>(original.data()),original.size());
            in.read(reinterpret_cast<char*>(expected.data()),expected.size());
            check(bool(in) && msg==original,"reference data");
            Hash h;Timer t;
            Stream cold(c);
            auto result=cold.cold(h,seed0,msg);
            times.push_back(t.elapsed()*1000);
            check(pk==cold.pk() && expected==result,"stream/full mismatch");
            n++;
        }
    }
    std::sort(times.begin(),times.end());
    unsigned height=*std::max_element(c.h.begin(),c.h.end());
    std::cout<<c.p.id<<" equal "<<n<<" xof_original "<<c.p.guards*width<<" xof_slice "<<32*(c.p.m()-c.p.L)*width
        <<" tree_original "<<(2u<<height)-1<<" tree_stack "<<height
        <<" median_ms "<<(times[(n-1)/2]+times[n/2])/2<<std::endl;
}
}
int main(int argc,char** argv){
    try{
        int count=argc>1?std::stoi(argv[1]):8;
        hf::check(count>0 && count<=80,"count");
        std::vector<int> ids{204,205,206,208,209};
        if(argc>2 && std::string(argv[2])=="--dual")ids={212,213,214,215,216,217,218,219};
        if(argc>2 && std::string(argv[2])=="--low")ids={220,221,222,223,224,225,226,227};
        if(argc>2 && std::string(argv[2])=="--fixed")ids={228,229,230,231,232,233,234,235};
        for(auto i:ids)for(auto& c:trial::choices)if(c.p.id==i)trial::stream_check(c,count);
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
