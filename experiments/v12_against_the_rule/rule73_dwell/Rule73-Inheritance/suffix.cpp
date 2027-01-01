// Build the suffix order of y and measure every right-special factor via adjacent suffixes.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(int argc, char **argv){
 if(argc!=2)return 2;
 int N=atoi(argv[1]); assert(N>1323000);
 FILE *f=fopen("words.bin","rb"); assert(f);
 vector<uint8_t> w(N), y(N);
 if(fread(w.data(),1,N,f)!=size_t(N))return 3;
 fclose(f);
 vector<U> key(N+1);
 vector<int> sa(N);
 for(int i=N-1;i>=0;--i){y[i]=w[i]&1;key[i]=(key[i+1]>>1)|(U(y[i])<<63);sa[i]=i;}
 // Zero padding respects lexicographic order when one suffix is shorter.
 sort(sa.begin(),sa.end(),[&](int i,int j){
   if(key[i]!=key[j])return key[i]<key[j];
   int c=memcmp(y.data()+i,y.data()+j,N-max(i,j));
   return c?c<0:i>j;
 });
 FILE *out=fopen("order.bin","wb");assert(out);
 if(fwrite(sa.data(),sizeof(int),N,out)!=size_t(N))return 4;
 fclose(out);
 for(int cut: {0,838886,1323886,2250000,3200000,4100000,4600000}){
   if(cut>=N)continue;
   array<tuple<int,int,int>,2> best{};
   int i=-1;
   for(int j:sa){
     if(j<cut)continue;
     if(i>=0){
       int d=0,limit=N-max(i,j);
       U z=key[i]^key[j]; if(z)d=__builtin_clzll(z);
       else {d=64;while(d<limit&&y[i+d]==y[j+d])d++;}
       if(d>=7&&d<limit){
         assert(!y[i+d]&&y[j+d]);int a=w[i+d-7],b=w[j+d-7];
         assert((a==63&&b==127)||(a==34&&b==2));
         int kind=(a==34);
         best[kind]=max(best[kind],make_tuple(d,i,j));
       }
     }
     i=j;
   }
   cout<<"cut="<<cut;
   for(auto [d,i,j]:best) cout<<" ["<<d<<" "<<i<<" "<<j<<"]";
   cout<<endl;
 }
}
