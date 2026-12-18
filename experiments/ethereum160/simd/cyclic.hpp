#pragma once
// One Keccak state in five 512-bit registers. Pi moves a lane (x,y) to
// (y, 2x+3y) over the five element coordinate set. Most rounds only need
// cyclic shifts to place all the chi inputs in matching register lanes.
namespace cyclic {
using u64=uint64_t;
#ifdef EMULATE_CYCLIC
struct I {
    u64 v[8];
    u64& operator[](int i){return v[i];}
    const u64& operator[](int i)const{return v[i];}
};
inline I load(const u64* x){return I{x[0],x[1],x[2],x[3],x[4],0,0,0};}
inline void store(u64* p,I x){for(int i=0;i<5;i++)p[i]=x[i];}
inline I perm(I a,I index){
    I out{};for(int k=0;k<5;k++)out[k]=a[index[k]];return out;
}
inline I X(I a,I b){for(int k=0;k<5;k++)a[k]^=b[k];return a;}
inline I parity(I a,I b,I c){return X(a,X(b,c));}
inline I chi(I a,I b,I c){for(int k=0;k<5;k++)a[k]^=(~b[k])&c[k];return a;}
inline I rol(I a,I b){for(int k=0;k<5;k++)a[k]=(a[k]<<b[k])|(a[k]>>((64-b[k])%64));return a;}
inline I rol1(I a){return rol(a,I{1,1,1,1,1});}
inline I iota(I x,u64 r){x[0]^=r;return x;}
inline I vec(int a,int b,int c,int d,int e){return I{u64(a),u64(b),u64(c),u64(d),u64(e)};}
#else
using I=__m512i;
inline I load(const u64* x){return _mm512_maskz_loadu_epi64(31,x);}
inline void store(u64* p,I x){_mm512_mask_storeu_epi64(p,31,x);}
inline I perm(I a,I index){return _mm512_permutexvar_epi64(index,a);}
inline I X(I a,I b){return _mm512_xor_si512(a,b);}
inline I parity(I a,I b,I c){return _mm512_ternarylogic_epi64(a,b,c,0x96);}
inline I chi(I a,I b,I c){return _mm512_ternarylogic_epi64(a,b,c,0xd2);}
inline I rol(I a,I b){return _mm512_rolv_epi64(a,b);}
inline I rol1(I a){return _mm512_rol_epi64(a,1);}
inline I iota(I x,u64 r){return X(x,_mm512_set_epi64(0,0,0,0,0,0,0,r));}
inline I vec(int a,int b,int c,int d,int e){return _mm512_setr_epi64(a,b,c,d,e,0,0,0);}
#endif
constexpr int inv(int n){return (n*n*n)%5;}
constexpr int rho[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
inline I shift(I x,int k){
    return k?perm(x,vec(k,(k+1)%5,(k+2)%5,(k+3)%5,(k+4)%5)):x;
}
template<int A,int H>constexpr int word(int r,int l){
    int x=A==5?r:(l*inv(H))%5;
    int y=A==5?(l*inv(H))%5:(r+25-A*x)%5;
    return 5*y+x;
}
template<int A,int H>inline I rotations(int r){
    return vec(rho[word<A,H>(r,0)],rho[word<A,H>(r,1)],rho[word<A,H>(r,2)],
               rho[word<A,H>(r,3)],rho[word<A,H>(r,4)]);
}
// A<5 stores word (x,y) in register A*x+y and lane H*x.
// A=5 denotes vertical registers, with x fixed and lane H*y.
template<int A,int H>inline __attribute__((always_inline)) void round(I* data,u64 rc){
    I theta[5],u[5];
    if constexpr(A==5){
        #pragma unroll
        for(int i=0;i<5;i++){
            I d=X(data[(i+4)%5],rol1(data[(i+1)%5]));
            I two=X(d,shift(d,1));
            theta[i]=parity(two,shift(two,2),shift(d,4));
        }
    }else{
        I c=parity(parity(data[0],data[1],data[2]),data[3],data[4]);
        I d=X(shift(c,5-H),rol1(shift(c,H)));
        #pragma unroll
        for(int i=0;i<5;i++)theta[i]=d;
    }
    #pragma unroll
    for(int i=0;i<5;i++)u[i]=rol(X(data[i],theta[i]),rotations<A,H>(i));
    if constexpr(A==4){
        // Pi leaves complete rows. Restore the ordinary order for the next six rounds.
        #pragma unroll
        for(int i=0;i<5;i++){
            int y=(3*i)%5;
            int k=(3*y*H)%5;
            I x=perm(u[i],vec(k,(k+H)%5,(k+2*H)%5,(k+3*H)%5,(k+4*H)%5));
            data[y]=chi(x,shift(x,1),shift(x,2));
        }
    }else{
        // Under pi, the register becomes C*x'+D*y'. Align by y' for
        // chi, then restore the column alignment needed by theta.
        constexpr int C=A==5?1:A+1,D=A==5?3:(3*A)%5;
        constexpr int L=A==5?H:(H*inv(C))%5;
        constexpr int R=A==5?5-H:(3*L*inv(D))%5;
        I aligned[5];
        #pragma unroll
        for(int i=0;i<5;i++)aligned[i]=shift(u[i],(L*i)%5);
        #pragma unroll
        for(int i=0;i<5;i++){
            I z=chi(aligned[i],aligned[(i+C)%5],aligned[(i+2*C)%5]);
            data[D?(i*inv(D))%5:i]=shift(z,(R*i)%5);
        }
    }
    data[0]=iota(data[0],rc);
}
__attribute__((noinline)) inline void permutation(u64* x){
    I a[5];
    #pragma unroll
    for(int i=0;i<5;i++)a[i]=load(x+5*i);
    #pragma clang loop unroll(disable)
    for(unsigned r=0;r<24;r+=6){
        round<0,1>(a,hf::rc[r+0]);
        round<5,3>(a,hf::rc[r+1]);
        round<2,3>(a,hf::rc[r+2]);
        round<3,1>(a,hf::rc[r+3]);
        round<1,3>(a,hf::rc[r+4]);
        round<4,2>(a,hf::rc[r+5]);
    }
    #pragma unroll
    for(int j=0;j<5;j++)store(x+j*5,a[j]);
}
}
namespace cyclic {
inline I index8(int a,int b,int c,int d,int e,int f,int g,int h){
#ifdef EMULATE_CYCLIC
    return I{u64(a),u64(b),u64(c),u64(d),u64(e),u64(f),u64(g),u64(h)};
#else
    return _mm512_setr_epi64(a,b,c,d,e,f,g,h);
#endif
}
inline I pick(I a,I index,I b){
#ifdef EMULATE_CYCLIC
    I t;for(int k=0;k<8;k++)t[k]=index[k]<8?a[index[k]]:b[index[k]-8];return t;
#else
    return _mm512_permutex2var_epi64(a,index,b);
#endif
}
// Transition from columns with lane 3y to diagonals 3x+y with lane 3x.
// Output cell (r,j) is input (2j, 3r+2j) with indices reduced modulo 5.
inline __attribute__((always_inline)) void regroup(I* z){
    I ab=pick(z[0],index8(0,10,3,8,1,11,4,9),z[2]);
    I cd=pick(z[4],index8(4,9,2,12,0,10,3,8),z[1]);
    I lastAB=pick(z[0],vec(2,12,0,0,0),z[2]);
    I lastCD=pick(z[4],vec(1,11,0,0,0),z[1]);
    I v01=pick(ab,index8(0,1,8,9,2,3,10,11),cd);
    I v23=pick(ab,index8(4,5,12,13,6,7,14,15),cd);
    I v4=pick(lastAB,vec(0,1,8,9,0),lastCD);
    I e=z[3];
    z[0]=pick(v01,vec(0,1,2,3,11),e);
    z[1]=pick(v01,vec(4,5,6,7,9),e);
    z[2]=pick(v23,vec(0,1,2,3,12),e);
    z[3]=pick(v23,vec(4,5,6,7,10),e);
    z[4]=pick(v4,vec(0,1,2,3,8),e);
}
__attribute__((noinline)) inline void four(u64* x){
    I a[5];
    #pragma unroll
    for(int i=0;i<5;i++)a[i]=load(x+5*i);
    #pragma clang loop unroll(disable)
    for(unsigned r=0;r<24;r+=4){
        round<0,1>(a,hf::rc[r+0]);
        regroup(a);
        round<3,3>(a,hf::rc[r+1]);
        round<1,4>(a,hf::rc[r+2]);
        round<4,1>(a,hf::rc[r+3]);
    }
    #pragma unroll
    for(int j=0;j<5;j++)store(x+j*5,a[j]);
}
}
