// Test the two last rows by undoing a single copy of each repeated word.
// C++17 little endian, GCC on x86-64. The first inward bit is the low bit.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t; using V=__uint128_t;
constexpr int N=5501750,K=111, M=(1<<24)-1;
constexpr V keep=(V(1)<<K)-1;
struct Row{
 U a[8];
 U cut(int i)const{int b=i/64,d=i%64;return d? a[b]>>d|a[b+1]<<(64-d) : a[b];}
 V sl(int i)const{return cut(i)|(V(cut(i+64))<<64);}
};
int loss(int h,int l){
 int g=2-h/3;
 auto b=[&](int j){return ("111010100000"[((50+3*h-g-j)%12+12)%12]-'0')^(j==0);};
 int j=l;while(b(j)==b(j-l))j++;assert(j<=l+12);return j+g;
}
Row phase(Row x,int h){
 U a[9]={0b10000000101011100};
 for(int i=0;i<8;i++){a[i]|=x.a[i]<<17;a[i+1]|=x.a[i]>>47;}
 for(int j=0;j<h;j++)for(int i=0;i<8;i++){
   U l=a[i],c=l>>1|a[i+1]<<63,r=l>>2|a[i+1]<<62;
   a[i]=~(l|c|r)|(c&(l^r));
 }
 int d=17-2*h;for(int i=0;i<8;i++)x.a[i]=a[i]>>d|a[i+1]<<(64-d);
 return x;
}
V mask(int k){assert(k>=0&&k<=127);return (V(1)<<k)-1;}
int bucket(V v){U x=U(v)^U(v>>64)*0x9e3779b97f4a7c15ULL; x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x&M;}
struct Test{
 vector<int> head,nxt;vector<V> pat;
 Row x;int b,h,n,s; long long hits=0,seen=0,look=0,roots=0;
 int dn[161];int len[400];pair<int,int> options[400][32];int first[402];int mx;
 Test(int n0): head(M+1,-1),nxt(N),pat(N),n(n0),s(n0-1){}
 void check(V val){
   ++look;
   for(int i=head[bucket(val)];i!=-1;i=nxt[i])if(pat[i]==val){
    ++seen;int q=b-i;
    if(q>0 && q%4==0 && n*q<=b+1){
      if(hits++<6)cout<<"possible phase="<<h<<" b="<<b<<" q="<<q<<endl;
    }
   }
 }
 void visit(int pos,int written,V history){
   int rem=K-written; assert(rem>0);
   V now=history|((x.sl(pos)&mask(rem))<<written);check(now);
   for(int j=first[pos];j<pos+rem-s*4;j=first[j+1]){
    for(int k=0;k<len[j];k++){
     auto [d,end]=options[j][k];
     if(end-pos>=rem)break;
     int w=written+end-pos;
     visit(end+d,w,now&mask(w));
    }
   }
 }
 void trials(){
   V a=x.sl(0);int r=0,ds[160];mx=0;
   for(int d=4;d<160;d+=2){
      int w=dn[d];if(w>=K)continue;assert(w>=0);
      if(!((a^x.sl(d))&mask(w))){ds[r++]=d;mx=max(mx,d+w+(K-w)*n/s);}
   }
   roots+=r;
   mx=max(mx,K*n/s);assert(mx<350);
   memset(len,0,(mx+1)*sizeof(int));
   // list all n equal adjacent copies, indexed by first letter
   for(int d=4;d*s<K;d+=2){
     int stop=mx-n*d;if(stop<0)break;
     for(int i=0;i<=stop;i+=64){
      int j=0, span=s*d;
      V z=~(x.sl(i)^x.sl(i+d));
      if(span>64){
        V u=~(x.sl(i)^x.sl(i+d));U tail=~(x.cut(i+128)^x.cut(i+128+d));
        z=u;
        for(int k=1;k<64;k*=2)z&=z>>k;
        V rest=(u>>64)|(V(tail)<<64);
        for(int k=1;k<span-64;k*=2)rest&=rest>>min(k,span-64-k);
        z&=rest;
      }else for(int k=1;k<span;k*=2)z&=z>>min(k,span-k);
      U bits=U(z);if(stop-i<63)bits&=(U(1)<<(stop-i+1))-1;
      while(bits){j=i+__builtin_ctzll(bits);bits&=bits-1;
        V v=x.sl(j)&mask(d);if(!v||v==mask(d))continue;
        assert(len[j]<32);options[j][len[j]++]={d,j+s*d};}
     }
   }
   first[mx+1]=500;
   for(int j=mx;j>=0;j--)first[j]=len[j]?j:first[j+1];
   // start inside a fixed part, or inside the first power
   visit(0,0,0);
   for(int k=0;k<r;k++){int d=ds[k],w=dn[d];visit(d+w,w,a&mask(w));}
 }
 void run(const vector<Row>&data,int hp){
  h=hp;
  for(int d=4;d<160;d+=2)dn[d]=s*d-loss(h,d);
  for(int i=4;i<N;i++){
   x=phase(data[i],h);V y=x.sl(0)&keep;int k=bucket(y);
   for(int j=head[k];j!=-1;j=nxt[j])assert(pat[j]!=y);
   pat[i]=y;nxt[i]=head[k];head[k]=i;
  }
  for(b=215;b<N;b++){
   x=phase(data[b],h);trials();
   if(b%1000000==0)cerr<<"step "<<b<<" "<<look<<endl;
  }
  cout<<"phase "<<h<<" rows "<<N-4<<" roots "<<roots<<" lookups "<<look<<" matches "<<seen<<" survivors "<<hits<<endl;
 }
};
int main(int argc,char**argv){
 assert(argc==4);int n=atoi(argv[2]);assert(n==3||n==4);
 vector<Row> data(N);ifstream f(argv[1],ios::binary);assert(f.read((char*)data.data(),sizeof(Row)*N));
 Test(n).run(data,atoi(argv[3]));
 return 0;
}
