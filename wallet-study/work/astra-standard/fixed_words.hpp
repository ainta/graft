#pragma once
// For the small subset of profiles whose *full* mixed-radix product
// is below 2^190. Public lookup data, one table per parameter set.
#include <mutex>
#include <memory>
namespace ranked {
using namespace gs;
struct Count {
    u64 lo=0,mi=0,hi=0;
    bool less(const Count& b)const{
        if(hi!=b.hi)return hi<b.hi;
        if(mi!=b.mi)return mi<b.mi;
        return lo<b.lo;
    }
    void add(const Count& b){
        using Wide=unsigned __int128;
        Wide t=Wide(lo)+b.lo;lo=u64(t);
        t=Wide(mi)+b.mi+(t>>64);mi=u64(t);
        t=Wide(hi)+b.hi+(t>>64);hi=u64(t);
        check(!(t>>64),"suffix counter overflow");
    }
    void subtract(const Count& b){
        u64 borrow=lo<b.lo;
        lo-=b.lo;
        u64 upper=mi<b.mi || (mi==b.mi && borrow);
        mi-=b.mi+borrow;
        hi-=b.hi+upper;
    }
    void reduce_bit(unsigned bit,const Count& mod){
        hi=(hi<<1)|(mi>>63);mi=(mi<<1)|(lo>>63);lo=(lo<<1)|bit;
        if(!less(mod))subtract(mod);
    }
};
static_assert(sizeof(Count)==24);
struct Table {
    unsigned stride,n;
    std::vector<Count> tab;
    explicit Table(const Parameters& p):stride(p.T+1),n(p.w.size()),tab((n+1)*stride){
        tab[n*stride].lo=1;
        for(unsigned i=n;i-->0;){
            Count running{};
            for(unsigned j=0;j<stride;j++){
                running.add(tab[(i+1)*stride+j]);
                if(j>p.w[i])running.subtract(tab[(i+1)*stride+j-p.w[i]-1]);
                tab[i*stride+j]=running;
            }
        }
        check(tab[p.T].hi && (tab[p.T].hi>>63)==0,"suffix count range");
    }
    void unrank(const Parameters& p,const B32& hash,Vec& out)const{
        Count rank{};
        const auto& mod=tab[p.T];
        for(auto item:hash)for(int d=7;d>=0;d--)rank.reduce_bit((item>>d)&1,mod);
        out.resize(n);
        unsigned left=p.T;
        for(unsigned i=0;i<n;i++){
            const auto* row=tab.data()+(i+1)*stride;
            unsigned d=0;
            while(d<=left && d<=p.w[i] && !rank.less(row[left-d])){
                rank.subtract(row[left-d]);d++;
            }
            check(d<=left && d<=p.w[i],"unranking exhausted digit");
            out[i]=byte(d);left-=d;
        }
        check(!left && !(rank.lo|rank.mi|rank.hi),"unranking remainder");
    }
};
inline const Table& table(const Parameters& p){
    // Profile identifiers in the generated list are unique in this program.
    static std::array<std::once_flag,256> once;
    static std::array<std::unique_ptr<Table>,256> all;
    check(p.id>=228 && p.id<256,"table parameters");
    std::call_once(once[p.id],[&](){all[p.id]=std::make_unique<Table>(p);});
    return *all[p.id];
}
}
