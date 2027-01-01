#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr int N=823543+500000+343;
struct Obs{U x[6];};
struct Key{U key; int m,d;};
inline U get(const Obs& o,int pos){
 int j=pos/64,k=pos%64;
 return k?(o.x[j]>>k)|(o.x[j+1]<<(64-k)):o.x[j];
}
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
constexpr U mask=(1ul<<23)-1;
uint16_t predict(const Obs& obs,U fill,const Obs* src,int d,const unsigned char* truth){
 U w[19]; copy_n(obs.x,5,w); fill_n(w+5,14,fill);
 w[5]=(w[5]&~mask)|obs.x[5];
 if(src){
   for(int r=0;r<3;r++){
     U v=get(*src,d+64*r);
     w[5+r]=(w[5+r]&mask)|(v<<23);
     w[6+r]=(w[6+r]&~mask)|(v>>41);
   }
 }
 int first=0;
 for(int h=343;h;h--){
  const int end=(1+3*(h-1)+63)/64;
  U carry=0b10000000101;
  for(int j=0;j<end;j++){
   U z=w[j], p=F((z<<11)|carry),q=F((z>>39)|(w[j+1]<<25));
   carry=z>>53;
   w[j]=(p&((U(1)<<50)-1))|(q<<50);
  }
  if(!first && (w[0]&1)!=truth[344-h])first=344-h;
 }
 return first+1024*(w[0]&1);
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int begin=atoi(argv[1]),end=atoi(argv[2]);assert(begin>=0&&end>begin&&end<=N-343&&end>=65536);
 vector<Obs> v(end+343); vector<unsigned char> y(end+343); FILE* f=fopen("wall.bin","rb"); assert(f);
 for(int i=0;i<end+343;i++){
  U row[17]; if(fread(row,8,17,f)!=17)return 2;
  for(int k=0;k<6;k++)v[i].x[k]=rev(row[16-k]);
  v[i].x[5]&=mask; y[i]=v[i].x[0]&1;
 }
 fclose(f);
 vector<Key> dict;
 for(int m=0;m<65536;m++)for(int d:{65,97,129})dict.push_back({get(v[m],d-64),m,d});
 sort(dict.begin(),dict.end(),[](auto a,auto b){return tie(a.key,a.m,a.d)<tie(b.key,b.m,b.d);});
 vector<array<uint16_t,5>> out(end-begin);
 #pragma omp parallel for schedule(dynamic,128)
 for(int i=begin;i<end;i++){
   auto p=&y[i]; auto& q=out[i-begin];
   q[0]=predict(v[i],0,nullptr,0,p);
   q[1]=predict(v[i],~U(0),nullptr,0,p);
   U val=get(v[i],343-64);
   int r=lower_bound(dict.begin(),dict.end(),val,[](const auto& a,U k){return a.key<k;})-dict.begin(),l=r-1;
   for(int j=0;j<3;j++){
    bool left=r==int(dict.size())||(l>=0 && (dict[l].key^val)<=(dict[r].key^val));
    Key z=left?dict[l--]:dict[r++];
    q[2+j]=predict(v[i],~U(0),&v[z.m],z.d,p);
   }
 }
 f=fopen(argv[3],"wb");assert(f);if(fwrite(out.data(),sizeof(out[0]),out.size(),f)!=out.size())return 1;return fclose(f);
}
