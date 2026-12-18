// Five columns, one row per lane. The first five lanes in each register
// carry state. A small transpose puts each column in its next round's row.
__attribute__((noinline)) inline void keccak_one(u64* a) {
    using I=__m512i;
    // Store state as rows at the start of a round.
    I x[5];
    #pragma unroll
    for(int j=0;j<5;j++) x[j]=_mm512_maskz_loadu_epi64(31,a+5*j);
    static constexpr int rho[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
    I turn[5], order[5];
    #pragma unroll
    for(int j=0;j<5;j++){
        turn[j]=_mm512_setr_epi64(rho[5*j],rho[5*j+1],rho[5*j+2],rho[5*j+3],rho[5*j+4],0,0,0);
        // For old row j, new y = 2*x + 3*j (mod 5). Solve for x.
        order[j]=_mm512_setr_epi64(j,(3+j)%5,(1+j)%5,(4+j)%5,(2+j)%5,0,0,0);
    }
    const I left=_mm512_setr_epi64(4,0,1,2,3,0,0,0);
    const I right=_mm512_setr_epi64(1,2,3,4,0,0,0,0);
    #pragma clang loop unroll(disable)
    for(unsigned r=0;r<24;r++){
        I c=_mm512_ternarylogic_epi64(x[0],x[1],x[2],0x96);
        c=_mm512_ternarylogic_epi64(c,x[3],x[4],0x96);
        I d=_mm512_xor_si512(_mm512_permutexvar_epi64(left,c),
                     _mm512_rol_epi64(_mm512_permutexvar_epi64(right,c),1));
        I b[5],z[5];
        #pragma unroll
        for(int j=0;j<5;j++){
            I t=_mm512_rolv_epi64(_mm512_xor_si512(x[j],d),turn[j]);
            b[j]=_mm512_permutexvar_epi64(order[j],t);
        }
        #pragma unroll
        for(int j=0;j<5;j++)
            z[j]=_mm512_ternarylogic_epi64(b[j],b[(j+1)%5],b[(j+2)%5],0xd2);
        z[0]=_mm512_xor_si512(z[0],_mm512_set_epi64(0,0,0,0,0,0,0,hf::rc[r]));
        // Transpose 5 columns back to 5 rows using only register shuffles.
        I ab=_mm512_unpacklo_epi64(z[0],z[1]), cd=_mm512_unpacklo_epi64(z[2],z[3]);
        I ef=_mm512_unpackhi_epi64(z[0],z[1]), gh=_mm512_unpackhi_epi64(z[2],z[3]);
        I rows02=_mm512_shuffle_i64x2(ab,cd,0x44);
        I rows13=_mm512_shuffle_i64x2(ef,gh,0x44);
        I row4=_mm512_shuffle_i64x2(ab,cd,0xaa);
        x[0]=_mm512_permutex2var_epi64(rows02,_mm512_setr_epi64(0,1,4,5,8,0,0,0),z[4]);
        x[1]=_mm512_permutex2var_epi64(rows13,_mm512_setr_epi64(0,1,4,5,9,0,0,0),z[4]);
        x[2]=_mm512_permutex2var_epi64(rows02,_mm512_setr_epi64(2,3,6,7,10,0,0,0),z[4]);
        x[3]=_mm512_permutex2var_epi64(rows13,_mm512_setr_epi64(2,3,6,7,11,0,0,0),z[4]);
        x[4]=_mm512_permutex2var_epi64(row4,_mm512_setr_epi64(0,1,4,5,12,0,0,0),z[4]);
    }
    #pragma unroll
    for(int j=0;j<5;j++)_mm512_mask_storeu_epi64(a+5*j,31,x[j]);
}
