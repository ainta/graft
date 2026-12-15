// Peak live payload requested with ordinary global C++ new during a cold signature.
// No time measurements. Entry points run serially. Excludes stacks, allocator
// metadata, malloc outside new, library runtime and verification.
#include <cstddef>
#include <cstdlib>
#include <limits>
#include <new>
namespace allocprobe {
struct alignas(std::max_align_t) Header{std::size_t size;bool charged;};
static bool enabled=false;
static std::size_t current=0,peak=0;
void* take(std::size_t n){
    if(n>std::numeric_limits<std::size_t>::max()-sizeof(Header))throw std::bad_alloc();
    auto p=static_cast<Header*>(std::malloc(sizeof(Header)+(n?n:1)));
    if(!p)throw std::bad_alloc();
    ::new(static_cast<void*>(p)) Header{n,enabled};
    if(enabled){current+=n;if(current>peak)peak=current;}
    return p+1;
}
void release(void* p) noexcept{
    if(!p)return;
    auto h=static_cast<Header*>(p)-1;
    if(h->charged)current-=h->size;
    h->~Header();
    std::free(h);
}
void begin(){if(current||enabled)std::abort();peak=0;enabled=true;}
std::size_t finish(){if(!enabled||current)std::abort();enabled=false;return peak;}
}
void* operator new(std::size_t n){return allocprobe::take(n);}
void* operator new[](std::size_t n){return allocprobe::take(n);}
void operator delete(void* p) noexcept{allocprobe::release(p);}
void operator delete[](void* p) noexcept{allocprobe::release(p);}
void operator delete(void* p,std::size_t) noexcept{allocprobe::release(p);}
void operator delete[](void* p,std::size_t) noexcept{allocprobe::release(p);}
#include "heap-stream.hpp"
namespace memorytest {
using namespace trial;
using namespace allocprobe;
std::size_t trial_case(const Config& c,unsigned offset,int index,const Key& pk,const Vec& sig,bool stream) {
    const auto seed=seq<32>(offset);
    auto message=exact<40>(sample_msg(index));
    Hash h;
    begin();
    if(stream){
        Stream x(c);
        const auto result=x.cold(h,seed,message);
        check(x.pk()==pk&&sig==result,"streaming vector");
    }else{
        Wallet x(c);
        const auto top=x.keygen_local(h,seed,1);
        const auto part=x.sign_inner(h,message);
        const auto block=x.make_block(h,x.branch(part.index),1);
        const auto result=assemble(c,part,block,top);
        check(x.pk()==pk&&sig==result,"tree vector");
    }
    return finish();
}
void run(const Config& c,int n){
    for(unsigned offset:{0,37,93}){
        auto series=std::string("../astra-standard/build/")+std::to_string(c.p.id)+(offset?"-"+std::to_string(offset):"")+".raw";
        std::ifstream f(series,std::ios::binary);
        for(int k=0;k<n;k++){
            Key pk;Message m;Vec sig(c.p.wire);
            f.read(reinterpret_cast<char*>(pk.data()),pk.size());
            f.read(reinterpret_cast<char*>(m.data()),m.size());
            f.read(reinterpret_cast<char*>(sig.data()),sig.size());
            check(f&&m==exact<40>(sample_msg(k)),"vector read");
            auto full=trial_case(c,offset,k,pk,sig,false);
            auto compact=trial_case(c,offset,k,pk,sig,true);
            check(full>compact&&compact>=sig.size(),"allocation counter");
            std::cout<<c.p.id<<','<<offset<<','<<k<<','<<full<<','<<compact<<'\n';
        }
    }
}
}
int main(int argc,char** argv) {
    using namespace memorytest;
    int n=argc>=2?std::stoi(argv[1]):4;
    check(n>0&&n<=80,"sample count");
    std::cout<<"id,seed_offset,message,ordinary_new_peak_bytes,stream_new_peak_bytes\n";
    const bool dual=argc>2 && std::string(argv[2])=="--dual";
    for(auto& c:choices){
        int id=c.p.id;
        if(dual ? (id==212||id==216||id==217) : (id==204||id==205||id==206||id==208||id==209))run(c,n);
    }
}
