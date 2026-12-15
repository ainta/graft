// Optional simultaneous openings of two independent graphs. Both always
// have the same shape. Their joint digest is the fixed lower WOTS target.
Route decode(const Digest& d)const {
    if(c.fans==1)return Scheme::decode(d);
    check(d<p.limit && c.fans==2,"two-graph challenge filter");
    return decode_pair(d);
}
template<size_t N>Route decode_pair(const Bytes<N>& d)const {
    Number<N> val(d);
    Route r;r.index=val.digit(1u<<p.height());
    r.owners.reserve(2*(p.r+1));r.words.reserve(2*p.r);
    for(int lane=0;lane<2;lane++){
        r.owners.push_back(val.digit(1u<<p.u));
        for(int j=0;j<p.r;j++){
            r.owners.push_back(val.digit(p.slots()));
            r.words.push_back(val.digit(p.N));
        }
    }
    return r;
}
Route split(const Route& r,unsigned k)const{
    Route v;v.index=2*r.index+k;
    v.owners.assign(r.owners.begin()+k*(p.r+1),r.owners.begin()+(1+k)*(p.r+1));
    v.words.assign(r.words.begin()+k*p.r,r.words.begin()+(1+k)*p.r);
    return v;
}
Point merge(Hash& h,u32 i,const Pair& x)const{
    return norm(h.h<21>(A(15,i),x[0],x[1]));
}
template<typename Fn>
Point fan_forest(Hash& h,const Route& r,Nodes& out,Fn fn)const{
    if(c.fans==1)return fn(r,out);
    Pair roots;
    for(unsigned j=0;j<2;j++){
        Nodes nodes;
        roots[j]=fn(split(r,j),nodes);
        out.insert(out.end(),nodes.begin(),nodes.end());
    }
    return merge(h,r.index,roots);
}
Point recover_fan(Hash& h,const Route& r,Nodes& nodes,int& off,bool simd){
    if(c.fans==1)return simd?recover(h,r,nodes,off):recover_graph(h,r,nodes,off);
    const int n=p.r*p.m()+p.u;
    if(!simd){
        Pair roots;
        for(unsigned k=0;k<2;k++){
            Nodes sub(nodes.begin()+k*n,nodes.begin()+(k+1)*n);
            int m=0;
            roots[k]=recover_graph(h,split(r,k),sub,m);
            check(m==n,"branch length");
        }
        off=2*n;return merge(h,r.index,roots);
    }
    const int L=p.L,m=p.m(),rlen=p.r,t=p.slots();
    check((m>L && m<=L+3) && p.pos.size()==m-L && p.pos[0]==L && p.pos.back()==L,"paired shape");
    q.n=0;
    for(int k=0;k<2;k++){
        for(int j=0;j<rlen;j++){
            unsigned owner=r.owners[k*(rlen+1)+j];
            int slot=t+r.owners[k*(rlen+1)+j+1];
            const auto& word=words[r.words[k*rlen+j]];
            for(int d=0;d<m;d++){
                if(!word[d])continue;
                bool edge=d<L;
                int heap=edge?((slot>>(L-1-d))^1):slot;
                q.push(A(edge?EDGE:GUARD,2*r.index+k,j,owner,heap,edge?0:d),nodes[k*n+j*m+d],p.caps[d]-word[d],p.caps[d]);
            }
        }
    }
    q.run(h);
    Pair x{};
    auto hashes=[&](Two<32> a,const Pair& left,const Pair& right){
        return norm(h.pair<1,width>(join(a,join(left,right))));
    };
    for(int j=rlen-1;j>=0;j--){
        const auto& a=r.owners;
        unsigned i=2*r.index;
        int u=a[j],v=a[rlen+1+j],s=t+a[j+1],z=t+a[rlen+2+j];
        auto addr=[&](int role){
            return Two<32>{A(role,i,j,u,s),A(role,i+1,j,v,z)};
        };
        auto siblings=[&](int d){return Pair{nodes[j*m+d],nodes[n+j*m+d]};};
        auto guards=siblings(L);
        if(m==L+1){
            if(j==rlen-1)x=norm(h.pair<1,width>(join(addr(NODE),guards)));
            else x=hashes(addr(NODE),guards,x);
        } else {
            auto second=siblings(L+1);
            auto two=join(guards,second);
            if(m==L+2){
                if(j==rlen-1)x=hashes(addr(NODE),guards,second);
                else x=norm(h.pair<1,width>(join(addr(NODE),join(two,x))));
            } else {
                auto three=join(two,siblings(L+2));
                if(j==rlen-1)x=norm(h.pair<1,width>(join(addr(NODE),three)));
                else x=norm(h.pair<1,width>(join(addr(NODE),join(three,x))));
            }
        }
        for(int d=L-1;d>=0;d--){
            x=steps(h,addr(EDGE),x,p.caps[d]);
            auto b=siblings(d);
            if(s&1)std::swap(x[0],b[0]);
            if(z&1)std::swap(x[1],b[1]);
            s>>=1;z>>=1;
            x=hashes(addr(NODE),x,b);
        }
    }
    unsigned s=(1u<<p.u)+r.owners[0],z=(1u<<p.u)+r.owners[rlen+1];
    for(int d=rlen*m;d<n;d++){
        Pair b{nodes[d],nodes[n+d]};
        if(s&1)std::swap(x[0],b[0]);
        if(z&1)std::swap(x[1],b[1]);
        s>>=1;z>>=1;
        x=hashes({A(OWNERS,2*r.index,0,0,s),A(OWNERS,2*r.index+1,0,0,z)},x,b);
    }
    off=2*n;
    return merge(h,r.index,x);
}
