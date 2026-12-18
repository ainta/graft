    // The same vector width as the GRAFT path. All public addresses and
    // Keccak suffixes follow the reference. One task builds W WOTS leaves.
    fast::Batch<20> leaf_batch(Hash& h,int layer,u32 tree,u32 first)const{
        constexpr unsigned W=fast::W;
        fast::Batch<74> a;
        for(unsigned j=0;j<W;j++)a[j]=join(join(P,address(layer,tree,5,first+j)),S);
        fast::Batch<800> x;
        fast::shake(h,a,reinterpret_cast<byte*>(&x),800);
        for(unsigned k=0;k<40;k++){
            fast::Batch<42> bases;
            for(unsigned j=0;j<W;j++)bases[j]=join(P,address(layer,tree,0,first+j,k));
            auto addr=fast::Header<42>::gather_from(bases);
            auto* pos=reinterpret_cast<byte*>(&x)+k*20;
            auto y=fast::walk(h,addr,fast::Node::load<20>(pos,800),15);
            y.store<20>(pos,800);
        }
        fast::Batch<20> result;
        for(unsigned j=0;j<W;j++)result[j]=h.h<20>(P,address(layer,tree,1,first+j),x[j]);
        return result;
    }
    L fors_wide(Hash& g,u32 tree,u32 leaf,const B32& d,Vec& sig,unsigned threads)const{
        constexpr unsigned W=fast::W;
        std::array<std::array<L,11>,17> parts;
        Vec secret(17*1024*20);
        jobs(16/W,threads,g,[&](Hash& h,unsigned i){
            fast::Batch<74> a;
            for(unsigned j=0;j<W;j++)
                a[j]=join(join(P,address(0,tree,6,leaf,0,(i*W+j)<<10)),S);
            fast::shake(h,a,secret.data()+i*W*1024*20,1024*20);
        });
        auto last=g.xof(1024*20,P,address(0,tree,6,leaf,0,16<<10),S);
        std::memcpy(secret.data()+16*1024*20,last.data(),last.size());
        Bytes<17*20> roots;
        jobs(17,threads,g,[&](Hash& q,unsigned k){
            auto* priv=secret.data()+k*1024*20;
            Tree x(1024);unsigned pick=slot(d,k);
            parts[k][0]=hf::read<20>(priv+20*pick);
            for(u32 i=0;i<1024;i+=W){
                fast::Batch<42> a;
                for(unsigned j=0;j<W;j++)a[j]=join(P,address(0,tree,3,leaf,0,(k<<10)+i+j));
                auto v=fast::compress(fast::Header<42>::gather_from(a),
                                      fast::Node::load<20>(priv+i*20,20));
                v.store<20>(reinterpret_cast<byte*>(x.data()+i),20);
            }
            q.p+=1024;q.calls+=1024;
            for(unsigned z=1;z<=10;z++){
                parts[k][z]=x[pick^1u];pick>>=1;
                const unsigned n=1024u>>z;
                unsigned i=0;
                for(;i+W<=n;i+=W){
                    fast::Batch<42> a;
                    for(unsigned j=0;j<W;j++)a[j]=join(P,address(0,tree,3,leaf,z,k*n+i+j));
                    auto* pos=reinterpret_cast<byte*>(x.data()+2*i);
                    auto l=fast::Node::load<20>(pos,40),r=fast::Node::load<20>(pos+20,40);
                    auto v=fast::compress<42,true>(fast::Header<42>::gather_from(a),l,&r);
                    v.store<20>(reinterpret_cast<byte*>(x.data()+i),20);
                }
                q.p+=i;q.calls+=i;
                for(;i<n;i++)x[i]=q.h<20>(P,address(0,tree,3,leaf,z,k*n+i),x[2*i],x[2*i+1]);
            }
            std::memcpy(roots.data()+k*20,x[0].data(),20);
        });
        for(auto& part:parts)for(auto& v:part)append(sig,v);
        return g.h<20>(P,address(0,tree,4,leaf),roots);
    }
    B32 randomizer(Hash& g,const U& m,L& R,unsigned& extra)const{
        // The initial R and every increment use the original big-endian order.
        for(u64 c=0;c<(1ULL<<32);c+=fast::W){
            fast::Batch<120> a;
            fast::Batch<20> candidates;
            for(unsigned j=0;j<fast::W;j++){
                candidates[j]=R;
                auto prefix=join(join(join(R,P),root),framing);
                auto* v=a[j].data();
                std::memcpy(v,prefix.data(),prefix.size());
                std::memcpy(v+prefix.size(),context.p,context.n);
                std::memcpy(v+prefix.size()+context.n,m.data(),40);
                for(int k=19;k>=0;k--)if(++R[k])break;
            }
            auto hashes=fast::hashes<32>(g,a);
            for(unsigned j=0;j<fast::W;j++)if((index(hashes[j])>>10)<(1u<<bits)){
                R=candidates[j];extra+=fast::W-1-j;return hashes[j];
            }
        }
        throw std::runtime_error("randomizer cap");
    }
