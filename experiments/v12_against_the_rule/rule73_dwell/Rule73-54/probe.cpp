// Test stability *within* the known 343 cells by hiding another 14 or 28.
// The prediction from 371 cells is used only where a policy calls for it.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
inline U rev(U a){
 a=__builtin_bswap64(a);
 a=((a&0x0f0f0f0f0f0f0f0full)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0full);
 a=((a&0x3333333333333333ull)<<2)|((a>>2)&0x3333333333333333ull);
 return ((a&0x5555555555555555ull)<<1)|((a>>1)&0x5555555555555555ull);
}
inline U single(U z){return ~(z|(z>>1)|(z>>2))|((z>>1)&(z>>2^z));}
inline U F(U x){
 for(int h=0;h<7;h++)x=single(x);
 return x;
}
int predict(const U *obs,int d){
 U w[19];copy_n(obs,d/64,w);fill_n(w+d/64,19-d/64,~U(0));
 w[d/64]=obs[d/64]|(~U(0)<<(d%64));
 for(int h=343;h;h--){
  const int end=(1+3*(h-1)+63)/64;
  U carry=0b10000000101;
  for(int j=0;j<end;j++){
   U z=w[j], p=F((z<<11)|carry),q=F((z>>39)|(w[j+1]<<25));
   carry=z>>53;
   w[j]=(p&((U(1)<<50)-1))|(q<<50);
  }
 }
 return w[0]&1;
}
int main(){
 const int N=823543+500000;
 vector<array<U,6>> v(N);vector<uint8_t> out(N);
 FILE* f=fopen("wall.bin","rb");assert(f);
 for(int i=0;i<N;i++){
  U row[17]; if(fread(row,8,17,f)!=17)return 2;
  for(int k=0;k<6;k++)v[i][k]=rev(row[16-k]);
 }
 fclose(f);
 #pragma omp parallel for schedule(dynamic,128)
 for(int i=0;i<N;i++){
  auto x=v[i].data();
  out[i]=predict(x,329)|(predict(x,315)<<1)|(predict(x,371)<<2);
 }
 f=fopen("probe.bin","wb");assert(f);if(fwrite(out.data(),1,out.size(),f)!=out.size())return 1;return fclose(f);
}
