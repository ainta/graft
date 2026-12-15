// Experiment. A stateless signing device and a separate public path service.
// Both entry points consume/return byte strings. They share no mutable state.
// The cache contains no secret. A complete signature must be verified before use.
struct Device {
    static Vec send(const Config& c,Hash& h,const B32& seed,const Message& m,unsigned cut) {
        Wallet d(c);
        check(d.detached()&&cut>0&&cut<unsigned(c.h[1]),"device format");
        d.derive(h,seed);
        check(d.root==Point{},"device has no root");
        auto p=d.sign_inner(h,m);
        unsigned i=p.index>>c.h[0],first=(i>>cut)<<cut,n=1u<<cut;
        auto start=h.p;
        Nodes y(n);
        for(unsigned j=0;j<n;j+=2){
            auto pair=d.keys(h,slot(1,first+j));
            y[j]=pair[0];y[j+1]=pair[1];
        }
        // Stop after the last sibling. The parent at height cut is already public.
        for(unsigned k=0;k<cut;k++){
            p.body.push_back(y.at(((i>>k)%y.size())^1));
            if(k+1<cut){
                for(unsigned j=0;j<y.size()/2;j++)
                    y[j]=d.parent(h,k+1,(first>>(k+1))+j,y[2*j],y[2*j+1],4);
                y.resize(y.size()/2);
            }
        }
        check(h.p-start==u64(n)*(c.leafcost+1)-2,"device cost");
        Vec packet;
        append(packet,p.salt);append(packet,be32(p.cm));append(packet,be32(p.cl));append(packet,be32(p.ci));
        append(packet,p.marker);append(packet,pack(p.body));
        check(packet.size()==49u+((c.device+cut)*162+7)/8,"device packet size");
        return packet;
    }
};
struct Host {
    // Serialization of the public cache, in top-down order for the directory,
    // then a counter, a packed WOTS ticket and a cut of 32 labels per entry.
    static Vec store(const Config& c,const Tree& top,const std::vector<Block>& blocks,unsigned cut) {
        Vec store;
        for(auto& row:top)for(auto& z:row)append(store,z);
        check(store.size()==c.topbytes,"top bytes");
        for(auto& b:blocks){
            append(store,be32(b.ct));append(store,b.ticket);
            for(auto& z:b.tree.at(cut))append(store,z);
        }
        return store;
    }
    static Vec finish(const Config& c,Hash& h,const Key& key,const Message& m,
                      const Vec& packet,const Vec& store,unsigned cut,Vec* witness=nullptr){
        check(key.back()%64==0 && cut>0 && cut<unsigned(c.h[1]),"public layout");
        check(packet.size()==49u+((c.device+cut)*162+7)/8,"packet bytes");
        Reader rd(packet);
        auto salt=rd.take<24>();auto cm=rd.take<4>();auto cl=rd.take<4>();auto ci=rd.take<4>();auto marker=rd.take<13>();
        Nodes labels=unpack(Span(packet.data()+rd.offset,packet.size()-rd.offset),c.device+cut);
        const auto P=hf::read<19>(key.data());
        auto A=[&](int role,unsigned i=0,int x=0,int y=0){return address(c.p,P,role,i,x,y);};
        auto digest=h.h(A(MESSAGE),marker,m,salt,cm);
        check(digest<c.p.limit,"route");
        auto index=gs::Number<32>(digest).digit(1u<<c.p.height());
        const unsigned b=c.h[1],a=c.h[2],i=index>>c.h[0],bucket=i>>b;
        const unsigned row=1u<<(b-cut),ticket=(bits*c.p.w.size()+7)/8,shard=4+ticket+row*width;
        check(store.size()==c.topbytes+u64(shard)*(1u<<a),"cache size");
        const byte* p=store.data()+c.topbytes+bucket*shard;
        auto ct=hf::read<4>(p);
        auto topSignature=unpack(Span(p+4,ticket),c.p.w.size());
        if(witness)witness->assign(p,p+shard);
        p+=4+ticket;
        Nodes y(row);
        for(unsigned j=0;j<row;j++)y[j]=hf::read<width>(p+width*j);
        unsigned first=bucket<<b;
        for(unsigned k=cut;k<b;k++){
            labels.push_back(y.at(((i>>k)%y.size())^1));
            if(k+1<b){
                for(unsigned j=0;j<y.size()/2;j++)
                    y[j]=norm(h.h<width>(A(PARENT,(first>>(k+1))+j,4,k+1),y[2*j],y[2*j+1]));
                y.resize(y.size()/2);
            }
        }
        labels.insert(labels.end(),topSignature.begin(),topSignature.end());
        p=store.data();
        for(unsigned k=0;k<a;k++){
            auto z=hf::read<width>(p+width*((bucket>>k)^1));
            labels.push_back(z);if(witness)append(*witness,z);
            p+=width*(1u<<(a-k));
        }
        check(p==store.data()+c.topbytes&&labels.size()==c.labels,"host shape");
        Vec sig;append(sig,salt);append(sig,cm);append(sig,cl);append(sig,ci);append(sig,ct);append(sig,marker);
        append(sig,pack(labels));check(sig.size()==c.p.wire,"output bytes");
        return sig;
    }
};

