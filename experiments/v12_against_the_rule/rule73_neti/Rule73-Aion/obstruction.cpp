// Audit consecutive sample comparisons needed by an additive row formula.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;using V=__uint128_t;
int ctz(V a){if(!a)return 128;return (U)a?__builtin_ctzll((U)a):64+__builtin_ctzll(a>>64);}
int main(int argc,char **argv){
 const int n=5501750,D=108;
 ifstream f("wall512.bin",ios::binary);assert(f);vector<V> a(n);
 for(V&x:a){U b[8];f.read((char*)b,64);assert(f);x=((V(b[1])<<64)|b[0])&((V(1)<<D)-1);}
 auto rev=[](U x){x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
 x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);
 x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);return __builtin_bswap64(x);};
 vector<int> o(n);iota(o.begin(),o.end(),0);
 vector<V>r(n);for(int i=0;i<n;i++)r[i]=(V(rev(a[i]))<<64)|rev(a[i]>>64);
 sort(o.begin(),o.end(),[&](int i,int j){return r[i]<r[j];});
 int mx=0,ii=0,jj=0;
 for(int j=1;j<n;j++){int d=ctz(a[o[j]]^a[o[j-1]]);if(d>mx)mx=d,ii=o[j],jj=o[j-1];}
 cout<<"max common depth "<<mx<<" "<<ii<<" "<<jj<<endl;assert(mx<D);
 // precompute shortest prefix containing any power of exponent k
 const int K=22;
 vector<array<unsigned char,K+1>> w(n);
 for(int i=0;i<n;i++){
  w[i].fill(D+1);
  for(int p=1;p<=D/3;p++){
    V z=~(a[i]^(a[i]>>p))&((V(1)<<(D-p))-1);
    int j=0;
    while(z){
      int start=ctz(z);z>>=start;j+=start;
      int l=ctz(~z);
      for(int k=3;k<=min(K,1+l/p);k++)w[i][k]=min((int)w[i][k],j+k*p);
      z>>=l;j+=l;
    }
  }
 }
 // At s=13+k, first k copies must be shared. Only s >= 19 is tested.
 for(int k=15;k>=15;k--){
   int len=13+k;
   long long pairs=0,survive=0;int best=0,bi=-1,bq=-1;
   for(int t=0;t<n;t++){
     int i=o[t];if(w[i][k]>=D)continue;
     for(int j=t+1;j<n;j++){
       int b=o[j];int c=ctz(a[i]^a[b]);if(c<w[i][k])break;
       int q=abs(i-b),l=min(i,b);
       if(l<len*q)continue;
       ++pairs;
       int y=k;
       while(y>6 && w[l-q*(k-y+1)][y-1]<=ctz(a[l-q*(k-y+1)]^a[l-q*(k-y)]))y--;
       if(k-y+1>best)best=k-y+1,bi=l,bq=q;
       if(y==6)survive++;
     }
   }
   cout<<"n="<<len+1<<" last_k="<<k<<" pairs="<<pairs<<" all="<<survive<<" best="<<best<<" m="<<bi<<" q="<<bq<<endl;
   if(survive)break;
 }
}
