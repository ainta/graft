    fast::Batch<width> key_batch(Hash& h,u32 first)const{
        constexpr unsigned W=fast::W;
        const size_t len=width*p.w.size();
        fast::Batch<64> a;
        for(unsigned j=0;j<W;j++)a[j]=join(A(WSEEDS,first+j),seed);
        std::array<byte,W*width*80> x;
        fast::shake(h,a,x.data(),len);
        for(unsigned k=0;k<p.w.size();k++){
            fast::Batch<32> bases;
            for(unsigned j=0;j<W;j++)bases[j]=A(WSTEP,first+j,0,k);
            auto addr=fast::Header<32>::gather_from(bases);
            auto* pos=x.data()+k*width;
            auto y=fast::walk(h,addr,fast::Node::load<width>(pos,len),p.w[k]);
            y.store<width>(pos,len);
        }
        fast::Batch<width> result;
        for(unsigned j=0;j<W;j++)
            result[j]=norm(h.h<width>(A(WLEAF,first+j),Span(x.data()+j*len,len)));
        return result;
    }
    Point single_leaf(Hash& h,u32 i)const{
        auto v=h.xof(width*p.w.size(),A(WSEEDS,i),seed);
        fast::Chains<32,width> q;
        std::array<Point,80> jobs;
        for(unsigned k=0;k<p.w.size();k++){
            jobs[k]=norm(hf::read<width>(v.data()+k*width));
            q.add(A(WSTEP,i,0,k),jobs[k],0,p.w[k]);
        }
        q.run(h);
        return norm(h.h<width>(A(WLEAF,i),Span(reinterpret_cast<const byte*>(&jobs),v.size())));
    }
