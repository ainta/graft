    // Evaluate independent guard trees with the same public shape in
    // lockstep. The previous layer has already supplied all shared roots.
    static fast::Node capture(Hash& h,fast::Addr a,fast::Node x,int steps,
                              Point* dst,int lane,int pick){
        if(!dst)return fast::walk(h,a,x,steps);
        if(!pick)*dst=x.at<width>(lane);
        for(int j=1;j<=steps;j++){
            x=fast::compress(a,x);
            if(j==pick)*dst=x.at<width>(lane);
            a.a[3]+=fast::splat(1ULL<<56);
        }
        h.p+=fast::W*steps;h.calls+=fast::W*steps;
        return x;
    }
    void owner_batch(Hash& h,Graph& graph,int layer,unsigned first,
                     const Route& route,Nodes& points)const{
        using fast::Node;
        const unsigned t=p.slots(),leaf=t+route.owners[layer+1];
        const auto& word=words[route.words[layer]];
        int lane=int(route.owners[layer])-int(first);
        bool save=graph.index==route.index && unsigned(lane)<fast::W;
        const byte* start=graph.starts.data()+width*(layer_base[layer]+first*owner_stride);
        Node tree[64];
        auto guard=fast::owners(A(GUARD,graph.index,layer,first,0,p.L));
        auto raw=fast::owners(A(NODE,graph.index,layer,first));
        auto edge=fast::owners(A(EDGE,graph.index,layer,first));
        // Heap indices are below 64 here. The low index byte is offset 29.
        auto at=[](fast::Addr base,unsigned v){
            base.a[3]|=fast::splat(u64(v)<<40);return base;
        };
        for(int depth=p.L;depth>=0;depth--){
            const unsigned begin=1u<<depth;
            const unsigned selected=leaf>>(p.L-depth);
            for(unsigned v=2*begin-1;v>=begin;v--){
                Node x;
                if(depth==p.L){
                    x=Node::load<width>(start,owner_stride*width);
                    start+=width;
                    auto* dst=save && v==selected?&points[layer*p.m()+depth]:nullptr;
                    x=capture(h,at(guard,v),x,p.caps[depth],dst,lane,p.caps[depth]-word[depth]);
                    if(layer+1<p.r){
                        auto child=Node::broadcast(graph.prev[v-t]);
                        x=fast::compress<32,true>(at(raw,v),x,&child);
                    }else x=fast::compress(at(raw,v),x);
                }else x=fast::compress<32,true>(at(raw,v),tree[v*2],&tree[v*2+1]);
                if(depth){
                    int j=depth-1;
                    auto* dst=save && v==(selected^1u)?&points[layer*p.m()+j]:nullptr;
                    x=capture(h,at(edge,v),x,p.caps[j],dst,lane,p.caps[j]-word[j]);
                }
                tree[v]=x;
            }
        }
        h.p+=fast::W*(2*t-1);h.calls+=fast::W*(2*t-1);
        tree[1].store<width>(reinterpret_cast<byte*>(graph.now.data()+first),width);
    }
