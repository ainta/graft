#pragma once
#if FAST_NATIVE
// One independent hash per vector lane. All addresses, suffixes and
// truncation rules match the scalar functions. No padding jobs are counted.
namespace fast {
using namespace both;
template<size_t N> using Batch=std::array<Bytes<N>,W>;
template<unsigned N> inline u64 word(const byte* src) {
    static_assert(N<=8);
    u64 t=0; std::memcpy(&t,src,N);return t;
}
template<size_t N> inline V gather(const byte* src,size_t stride){
    V v;
    #pragma unroll
    for(unsigned l=0;l<W;l++)v[l]=word<N>(src+l*stride);
    return v;
}
template<size_t N> inline void scatter(V v,byte* dest,size_t stride){
    #pragma unroll
    for(unsigned j=0;j<W;j++){u64 x=v[j];std::memcpy(dest+j*stride,&x,N);}
}
template<byte suffix,size_t Len> inline void init(V* a,const Batch<Len>& messages){
    static_assert(Len<136);
    #pragma unroll
    for(unsigned i=0;i<Len/8;i++)a[i]=gather<8>(reinterpret_cast<const byte*>(&messages)+8*i,Len);
    V last=splat(u64(suffix)<<(8*(Len%8)));
    if constexpr(Len%8)last|=gather<Len%8>(reinterpret_cast<const byte*>(&messages)+8*(Len/8),Len);
    a[Len/8]=last;
    a[16]|=splat(1ULL<<63);
}
template<size_t N>inline void extract(const V* a, byte* dest,size_t stride){
    #pragma unroll
    for(unsigned i=0;i<N/8;i++)scatter<8>(a[i],dest+8*i,stride);
    if constexpr(N%8)scatter<N%8>(a[N/8],dest+8*(N/8),stride);
}
template<size_t N,size_t Len>inline Batch<N> hashes(Hash& g,const Batch<Len>& messages) {
    static_assert(N<=32);
    V a[25]{};
    init<1>(a,messages);
    keccak(a); g.p+=W;g.calls+=W;
    Batch<N> res;
    extract<N>(a,reinterpret_cast<byte*>(&res),N);
    return res;
}
template<size_t Len>inline void shake(Hash& g,const Batch<Len>& inputs,byte* output,size_t bytes){
    V a[25]{};
    init<31>(a,inputs);
    g.calls+=W;
    for(size_t i=0;i<bytes;i+=136){
        keccak(a);g.p+=W;
        if(bytes-i>=136)extract<136>(a,output+i,bytes);
        else {
            Batch<136> end;
            extract<136>(a,reinterpret_cast<byte*>(&end),136);
            for(unsigned j=0;j<W;j++)std::memcpy(output+j*bytes+i,end[j].data(),bytes-i);
        }
    }
}
// Digest words stay transposed between chain steps. The third word holds
// four full bytes and, for GRAFT, the two high bits of the fifth byte.
struct Node {
    V x,y,z;
    template<size_t N> static Node load(const byte* p,size_t stride){
        static_assert(N==20||N==21);
        V z=gather<N-16>(p+16,stride);
        if constexpr(N==21)z&=splat(0xc0ffffffffULL);
        return {gather<8>(p,stride),gather<8>(p+8,stride),z};
    }
    template<size_t N> static Node load(const Batch<N>& v){
        return load<N>(reinterpret_cast<const byte*>(&v),N);
    }
    template<size_t N> static Node broadcast(const Bytes<N>& p){
        return {splat(word<8>(p.data())),splat(word<8>(p.data()+8)),splat(word<N-16>(p.data()+16))};
    }
    template<size_t N> void store(byte* p,size_t stride)const{
        scatter<8>(x,p,stride);scatter<8>(y,p+8,stride);scatter<N-16>(z,p+16,stride);
    }
    template<size_t N> Bytes<N> at(unsigned lane)const{
        u64 d[3]={x[lane],y[lane],z[lane]};
        return hf::read<N>(reinterpret_cast<const byte*>(d));
    }
};
template<size_t A>struct Header {
    static_assert(A==32||A==42);
    V a[(A+7)/8];
    static Header gather_from(const Batch<A>& src){
        Header h;
        auto p=reinterpret_cast<const byte*>(&src);
        #pragma unroll
        for(unsigned i=0;i<A/8;i++)h.a[i]=gather<8>(p+8*i,A);
        if constexpr(A==42)h.a[5]=gather<2>(p+40,A);
        return h;
    }
};
using Addr=Header<32>;
inline Addr owners(const Bytes<32>& a){
    Addr h;
    for(unsigned i=0;i<3;i++)h.a[i]=splat(word<8>(a.data()+8*i));
    h.a[3]=splat(word<8>(a.data()+24));
    #pragma unroll
    for(unsigned j=0;j<W;j++)h.a[3][j]+=u64(j)<<24;
    return h;
}
template<size_t A,bool two=false>
inline Node compress(const Header<A>& head,const Node& x,const Node* y=nullptr){
    V v[25]{};
    #pragma unroll
    for(unsigned j=0;j<A/8;j++)v[j]=head.a[j];
    if constexpr(A==32){
        v[4]=x.x;v[5]=x.y;
        if constexpr(two){
            v[6]=x.z|(y->x<<40);v[7]=(y->x>>24)|(y->y<<40);
            v[8]=(y->y>>24)|(y->z<<40);v[9]=(y->z>>24)|splat(1ULL<<16);
        }else v[6]=x.z|splat(1ULL<<40);
    }else{
        v[5]=head.a[5]|(x.x<<16);
        v[6]=(x.x>>48)|(x.y<<16);
        v[7]=(x.y>>48)|(x.z<<16);
        if constexpr(two){
            v[7]|=y->x<<48;
            v[8]=(y->x>>16)|(y->y<<48);
            v[9]=(y->y>>16)|(y->z<<48);
            v[10]=(y->z>>16)|splat(1ULL<<16);
        }else v[7]|=splat(1ULL<<48);
    }
    v[16]=splat(1ULL<<63);
    keccak(v);
    return {v[0],v[1],v[2]&splat(A==32?0xc0ffffffffULL:0xffffffffULL)};
}
template<size_t A> inline Node walk(Hash& g,Header<A> head,Node x,int steps){
    constexpr unsigned last=A==32?3:5;
    constexpr u64 inc=A==32?(1ULL<<56):256;
    for(int i=0;i<steps;i++){
        x=compress(head,x);
        head.a[last]+=splat(inc);
    }
    g.p+=W*steps;g.calls+=W*steps;
    return x;
}
// Chain lengths can be different. Retire each completed group before
// refilling its lanes. A short tail goes to the single-state path.
template<size_t A,size_t N,unsigned Limit=128>struct Chains {
    struct Task{Bytes<A> addr;Bytes<N>* label;unsigned end;};
    Task task[Limit];unsigned count=0;
    void add(Bytes<A> a,Bytes<N>& x,unsigned from,unsigned to){
        if(from==to)return;
        check(count<Limit && from<to && to<256,"chain length");
        a.back()=byte(from);task[count++]={a,&x,to};
    }
    void run(Hash& h){
        while(count>=W){
            Batch<A> a;
            Batch<N> x;
            unsigned take=256;
            #pragma unroll
            for(unsigned k=0;k<W;k++){
                a[k]=task[k].addr;
                x[k]=*task[k].label;
                take=std::min(take,task[k].end-a[k].back());
            }
            Node y=walk(h,Header<A>::gather_from(a),Node::load(x),take);
            y.store<N>(reinterpret_cast<byte*>(&x),N);
            for(int j=W-1;j>=0;j--){
                auto& t=task[j];
                *t.label=x[j];t.addr.back()+=take;
                if(t.addr.back()==t.end)t=task[--count];
            }
        }
        for(unsigned j=0;j<count;j++){
            auto& t=task[j];
            for(;t.addr.back()<t.end;t.addr.back()++){
                *t.label=h.h<N>(t.addr,*t.label);
                if constexpr(N==21)t.label->back()&=192;
            }
        }
        count=0;
    }
};
} // namespace fast
#endif
