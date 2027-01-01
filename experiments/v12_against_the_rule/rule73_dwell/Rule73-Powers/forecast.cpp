// Use only the d bits next to the wall. Fill unobserved sites uniformly.
// Store nearest interior bit in bit zero and update in chunks of 64.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cassert>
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
template<int D,int H> uint16_t predict(const U* x,U fill,const uint8_t *truth){
 uint16_t first=0;
 U w[19];
 for(int j=0;j<19;j++)w[j]=j<D/64?x[j]:fill;
 U mask=(U(1)<<(D%64))-1;
 w[D/64]=fill^((x[D/64]^fill)&mask);
 for(int h=H;h;h--){
  const int end=(1+3*(h-1)+63)/64;
  U carry=0b10000000101;
  for(int j=0;j<end;j++){
   U z=w[j], p=F((z<<11)|carry),q=F((z>>39)|(w[j+1]<<25));
   carry=z>>53;
   w[j]=(p&((U(1)<<50)-1))|(q<<50);
  }
  if(!first && (w[0]&1)!=truth[H-h+1]) first=H-h+1;
 }
 return first+1024*(w[0]&1);
}
int main(){
 FILE* in=fopen("wall.bin","rb");FILE* out=fopen("forecasts.bin","wb");assert(in&&out);
 static uint8_t y[823543];
 for(int i=0;i<823543;i++){
  U row[17]; if(fread(row,8,17,in)!=17)return 1;
  y[i]=row[16]>>63;
 }
 rewind(in);
 for(int i=0;i<823543-49;i++){
  U row[17],x[17];
  if(fread(row,8,17,in)!=17)return 1;
  for(int j=0;j<17;j++)x[j]=rev(row[16-j]);
  uint16_t p[]={0,0,predict<49,49>(x,0,y+i),predict<49,49>(x,~U(0),y+i)};
  if(i<823543-343){
   p[0]=predict<343,343>(x,0,y+i);
   p[1]=predict<343,343>(x,~U(0),y+i);
  }
  if(fwrite(p,2,4,out)!=4)return 2;
 }
 return fclose(out);
}
