#pragma once
#include <immintrin.h>
// Binary forms for X,Y,Z, each of 1,024 simultaneous choices.
struct alignas(64) Set { uint64_t b[16]; };
alignas(64) Set evals[1024];
void vectors(){
 for(unsigned i=0;i<1024;i++)for(int j=0;j<1024;j++)if(__builtin_parity(i&j))evals[i].b[j>>6]|=1ull<<(j&63);
}
struct Shape{unsigned short d[12],e[12],h;};
struct Pair{
  int u[12],v[12],steps[12],n,unseen;
  Pair(const Row &A,const Row &B) {
    for(int i=0;i<12;i++){
      for(int j=0;j<6;j++)if(A[j]>>i&1)u[i]=j;
      for(int j=0;j<6;j++)if(B[j]>>i&1)v[i]=6+j;
    }
    int used=1,seen=1<<u[0]|1<<v[0];n=0;
    while(seen!=4095){
      int before=seen;
      for(int p=1;p<12;p++){
        int x=seen>>u[p]&1,y=seen>>v[p]&1;
        if(x==y)continue;
        steps[n++]=p*2+x;
        seen|=1<<u[p]|1<<v[p];
        used|=1<<p;
      }
      assert(before!=seen);
    }
    unseen=__builtin_ctz(4095^used);
    assert(n==10);
  }
  Shape fill(const Row &r,int shift){
    Shape f={};int t[12]={};
    for(int j=1;j<6;j++)for(unsigned q=r[j];q;q&=q-1)f.d[__builtin_ctz(q)]=1<<(shift+j-1);
    for(int i=0;i<10;i++){
      int p=steps[i]/2;
      if(steps[i]&1)t[v[p]]=t[u[p]]^f.d[p];
      else t[u[p]]=t[v[p]]^f.d[p];
    }
    f.h=t[u[unseen]]^t[v[unseen]]^f.d[unseen];
    for(int p=0;p<12;p++)f.e[p]=t[u[p]]^(shift?0:f.d[p]);
    return f;
  }
};
inline bool fast4(const Shape &a,const Shape &b){
  Set X,Y,Z;
  int cycle=a.h|b.h;
  for(int j=0;j<2;j++){
    __m512i x=~_mm512_load_si512(evals[cycle].b+j*8),y=x,z=x;
    #pragma GCC unroll 11
    for(int p=1;p<12;p++){
      __m512i d=_mm512_load_si512(evals[a.d[p]|b.d[p]].b+j*8), e=_mm512_load_si512(evals[a.e[p]|b.e[p]].b+j*8);
      x=_mm512_ternarylogic_epi32(x,d,e,0xb0);
      y=_mm512_ternarylogic_epi32(y,d,e,0xd0);
      z=_mm512_ternarylogic_epi32(z,d,e,0x70);
    }
    __m512i common=_mm512_ternarylogic_epi32(x,y,z,0xe8);
    if(!j) common=_mm512_andnot_si512(_mm512_set_epi64(0,0,0,0,0,0,0,1),common);
    if(_mm512_test_epi64_mask(common,common))return false;
    _mm512_store_si512(X.b+j*8,x);_mm512_store_si512(Y.b+j*8,y);_mm512_store_si512(Z.b+j*8,z);
  }
  X.b[0]^=1;Y.b[0]^=1;

  alignas(64) int ys[1040]; int len=0;
  for(int j=0;j<16;j++)for(Bits q=Y.b[j];q;q&=q-1)ys[len++]=64*j+__builtin_ctzll(q);
  if(len==0)return true;
  _mm512_storeu_si512(ys+len,_mm512_setzero_si512());
  __m512i zlo=_mm512_load_si512(Z.b),zhi=_mm512_load_si512(Z.b+8);
  const __m512i mask=_mm512_set1_epi32(31),one=_mm512_set1_epi32(1);
  for(int j=0;j<16;j++)for(Bits q=X.b[j];q;q&=q-1){
    __m512i x=_mm512_set1_epi32(64*j+__builtin_ctzll(q));
    for(int h=0;h<len;h+=16){
      __m512i r=_mm512_xor_si512(x,_mm512_load_si512(ys+h));
      __m512i word=_mm512_permutex2var_epi32(zlo,_mm512_srli_epi32(r,5),zhi);
      __m512i bit=_mm512_sllv_epi32(one,_mm512_and_si512(r,mask));
      if(_mm512_test_epi32_mask(word,bit))return false;
    }
  }
  return true;
}
