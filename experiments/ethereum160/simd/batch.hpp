#pragma once
// Independent signature checks. Each lane has its own key and message.
// Return true exactly when all lanes accept. No proof or combined signature.
#if FAST_NATIVE
namespace many {
using namespace both;
using fast::W;
using fast::Batch;
using fast::Node;
using fast::Header;
using fast::V;
using Rec=paired::Record;

template<size_t N,size_t Cap>inline Batch<N> long_hash(Hash& h,const Batch<Cap>& inputs,unsigned len){
    check(len<=Cap,"hash capacity");
    auto p=reinterpret_cast<const byte*>(&inputs);
    V a[25]{};
    h.calls+=W;
    while(len>=136){
        for(unsigned i=0;i<17;i++)a[i]^=fast::gather<8>(p+8*i,Cap);
        fast::keccak(a);h.p+=W;
        p+=136;len-=136;
    }
    for(unsigned i=0;i<len/8;i++)a[i]^=fast::gather<8>(p+8*i,Cap);
    V tail=fast::splat(u64(1)<<(8*(len%8)));
    for(unsigned j=0;j<W;j++){
        u64 v=0;
        std::memcpy(&v,p+j*Cap+8*(len/8),len%8);
        tail[j]|=v;
    }
    a[len/8]^=tail;
    a[16]^=fast::splat(1ULL<<63);
    fast::keccak(a);h.p+=W;
    Batch<N> out;
    fast::extract<N>(a,reinterpret_cast<byte*>(&out),N);
    return out;
}
template<size_t N,size_t A>inline Batch<N> merge(Hash& h,const Batch<A>& addr,const Batch<N>& l,const Batch<N>& r){
    auto right=Node::load(r);
    auto y=fast::compress<A,true>(Header<A>::gather_from(addr),Node::load(l),&right);
    h.p+=W;h.calls+=W;
    Batch<N> out;
    y.template store<N>(reinterpret_cast<byte*>(&out),N);
    return out;
}
template<size_t N,size_t A>inline Batch<N> single(Hash& h,const Batch<A>& addr,const Batch<N>& x,unsigned steps=1){
    auto y=fast::walk(h,Header<A>::gather_from(addr),Node::load(x),steps);
    Batch<N> out;
    y.template store<N>(reinterpret_cast<byte*>(&out),N);
    return out;
}
bool graft(Hash& h,const gs::Scheme& scheme,const Rec* rows){
    using namespace gs;
    const auto& p=scheme.p;
    check((p.id==72||p.id==77) && p.m()==p.L+1 && !p.b && p.pos[0]==p.L,"wallet shape");
    Batch<19> prefix;
    Batch<width> root,t,l,r;
    Batch<32> a;
    std::array<Nodes,W> nodes;
    std::array<Route,W> route;
    Batch<121> challenge;
    auto A=[&](unsigned j,Role role,u32 index=0,int x=0,int y=0,int z=0,int w=0){
        return address(p,prefix[j],role,index,x,y,z,w);
    };
    for(unsigned j=0;j<W;j++){
        const auto& row=rows[j];
        if(row.sig.size()!=p.wire || (row.pk.back()&63))return false;
        prefix[j]=hf::read<19>(row.pk.data());
        root[j]=hf::read<width>(row.pk.data()+19);
        challenge[j]=join(join(join(A(j,MESSAGE),root[j]),row.msg),hf::read<28>(row.sig.data()));
        nodes[j]=unpack(Span(row.sig.data()+32,row.sig.size()-32),p.count());
    }
    auto digests=fast::hashes<32>(h,challenge);
    fast::Chains<32,width,W*112> q;
    for(unsigned j=0;j<W;j++){
        auto& rt=route[j];rt=scheme.decode(digests[j]);
        for(int k=0;k<p.r;k++){
            const auto& word=scheme.words[rt.words[k]];
            unsigned leaf=p.slots()+rt.owners[k+1];
            for(int i=0;i<p.m();i++)if(word[i]){
                bool edge=i<p.L;
                unsigned v=edge?((leaf>>(p.L-i-1))^1):leaf;
                auto a=A(j,edge?EDGE:GUARD,rt.index,k,rt.owners[k],v,edge?0:i);
                q.add(a,nodes[j][k*p.m()+i],p.caps[i]-word[i],p.caps[i]);
            }
        }
    }
    q.run(h);
    unsigned pos[W];
    for(int k=p.r-1;k>=0;k--){
        for(unsigned j=0;j<W;j++){
            auto& rt=route[j];
            pos[j]=p.slots()+rt.owners[k+1];
            a[j]=A(j,NODE,rt.index,k,rt.owners[k],pos[j]);
            l[j]=nodes[j][k*p.m()+p.L];
        }
        t=(k==p.r-1)?single(h,a,l):merge(h,a,l,t);
        for(int i=p.L-1;i>=0;i--){
            if(p.caps[i]){
                for(unsigned j=0;j<W;j++)
                    a[j]=A(j,EDGE,route[j].index,k,route[j].owners[k],pos[j]);
                t=single(h,a,t,p.caps[i]);
            }
            for(unsigned j=0;j<W;j++){
                const auto& sibling=nodes[j][k*p.m()+i];
                l[j]=pos[j]&1?sibling:t[j];
                r[j]=pos[j]&1?t[j]:sibling;
                pos[j]>>=1;
                a[j]=A(j,NODE,route[j].index,k,route[j].owners[k],pos[j]);
            }
            t=merge(h,a,l,r);
        }
    }
    unsigned off=p.r*p.m();
    for(unsigned j=0;j<W;j++)pos[j]=(1u<<p.u)+route[j].owners[0];
    for(int i=0;i<p.u;i++,off++){
        for(unsigned j=0;j<W;j++){
            l[j]=pos[j]&1?nodes[j][off]:t[j];
            r[j]=pos[j]&1?t[j]:nodes[j][off];
            pos[j]>>=1;
            a[j]=A(j,OWNERS,route[j].index,0,0,pos[j]);
        }
        t=merge(h,a,l,r);
    }
    Batch<57> code;
    for(unsigned j=0;j<W;j++){
        pos[j]=route[j].index;
        code[j]=join(join(A(j,WCODE,pos[j]),t[j]),hf::read<4>(rows[j].sig.data()+28));
    }
    auto d=fast::hashes<32>(h,code);
    Vec digits(p.w.size());
    for(unsigned j=0;j<W;j++){
        if(!scheme.code(d[j],digits))return false;
        for(unsigned k=0;k<p.w.size();k++)
            q.add(A(j,WSTEP,pos[j],0,k),nodes[j][off+k],p.w[k]-digits[k],p.w[k]);
    }
    q.run(h);
    Batch<32+80*width> ends;
    for(unsigned j=0;j<W;j++){
        std::memcpy(ends[j].data(),A(j,WLEAF,pos[j]).data(),32);
        std::memcpy(ends[j].data()+32,nodes[j].data()+off,p.w.size()*width);
    }
    off+=p.w.size();
    t=long_hash<width>(h,ends,32+width*p.w.size());
    for(auto& x:t)x=norm(x);
    for(int i=1;i<=p.a;i++,off++){
        for(unsigned j=0;j<W;j++){
            l[j]=pos[j]&1?nodes[j][off]:t[j];
            r[j]=pos[j]&1?t[j]:nodes[j][off];
            pos[j]>>=1;
            a[j]=A(j,PARENT,pos[j],0,i);
        }
        t=merge(h,a,l,r);
    }
    return off==unsigned(p.count()) && t==root;
}

bool lean(Hash& h,const Rec* rows){
    using namespace leanbench;
    Batch<20> P,root,l,r;
    Batch<42> a;
    Batch<120> challenge;
    unsigned idx[W],pos[W],tree[W],leaf[W];
    for(unsigned j=0;j<W;j++){
        if(rows[j].sig.size()!=length)return false;
        P[j]=hf::read<20>(rows[j].pk.data());
        root[j]=hf::read<20>(rows[j].pk.data()+20);
        auto start=join(join(hf::read<20>(rows[j].sig.data()),rows[j].pk),framing);
        std::memcpy(challenge[j].data(),start.data(),start.size());
        std::memcpy(challenge[j].data()+62,context.p,context.n);
        std::memcpy(challenge[j].data()+80,rows[j].msg.data(),40);
    }
    auto d=fast::hashes<32>(h,challenge);
    Batch<382> bases;
    for(unsigned j=0;j<W;j++){
        idx[j]=Benchmark::index(d[j]);
        tree[j]=idx[j]>>5;leaf[j]=idx[j]&31;
        std::memcpy(bases[j].data(),join(P[j],address(0,tree[j],4,leaf[j])).data(),42);
    }
    unsigned off=20;
    auto climb=[&](Batch<20>& t,int layer,unsigned role,unsigned height){
        for(unsigned z=1;z<=height;z++,off+=20){
            for(unsigned j=0;j<W;j++){
                auto y=hf::read<20>(rows[j].sig.data()+off);
                l[j]=pos[j]&1?y:t[j];r[j]=pos[j]&1?t[j]:y;pos[j]>>=1;
                a[j]=join(P[j],address(layer,tree[j],role,role==3?leaf[j]:0,z,pos[j]));
            }
            t=merge(h,a,l,r);
        }
    };
    for(unsigned k=0;k<17;k++){
        for(unsigned j=0;j<W;j++){
            pos[j]=(k<<10)+Benchmark::slot(d[j],k);
            a[j]=join(P[j],address(0,tree[j],3,leaf[j],0,pos[j]));
            l[j]=hf::read<20>(rows[j].sig.data()+off);
        }
        off+=20;
        auto t=single(h,a,l);
        climb(t,0,3,10);
        for(unsigned j=0;j<W;j++)std::memcpy(bases[j].data()+42+20*k,t[j].data(),20);
    }
    auto t=long_hash<20>(h,bases,382);
    for(unsigned layer=0;layer<3;layer++){
        unsigned height=layer==2?20:5;
        Batch<66> code;
        for(unsigned j=0;j<W;j++){
            tree[j]=idx[j]>>height;leaf[j]=idx[j]% (1u<<height);pos[j]=leaf[j];
            code[j]=join(join(join(P[j],address(layer,tree[j],7,leaf[j])),t[j]),
                         hf::read<4>(rows[j].sig.data()+off));
        }
        off+=4;
        auto digits=fast::hashes<32>(h,code);
        fast::Chains<42,20,W*40> q;
        std::array<std::array<L,40>,W> labels;
        for(unsigned j=0;j<W;j++){
            unsigned sum=0;
            for(unsigned k=0;k<40;k++){
                unsigned w=(digits[j][k/2]>>(k&1?0:4))&15;
                sum+=w;
                auto& label=labels[j][k];
                label=hf::read<20>(rows[j].sig.data()+off+20*k);
                q.add(join(P[j],address(layer,tree[j],0,leaf[j],k)),label,w,15);
            }
            if(sum!=375)return false;
        }
        off+=800;q.run(h);
        Batch<842> ends;
        for(unsigned j=0;j<W;j++){
            std::memcpy(ends[j].data(),join(P[j],address(layer,tree[j],1,leaf[j])).data(),42);
            std::memcpy(ends[j].data()+42,labels[j].data(),800);
            idx[j]=tree[j];
        }
        t=long_hash<20>(h,ends,842);
        climb(t,layer,2,height);
    }
    return off==length && t==root;
}
} // namespace many
#endif
