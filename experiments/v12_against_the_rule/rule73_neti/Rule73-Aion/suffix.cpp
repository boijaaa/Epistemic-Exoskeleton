// Exact prefix ranks for words (no hashing). Also compute border of the observed suffix.
#include <bits/stdc++.h>
using namespace std;
int main(){
 const int N=9200000;
 vector<unsigned char>b(N);
 ifstream f("y.bits",ios::binary);assert(f);
 for(int i=0;i<N;i+=8){int c=f.get();assert(c>=0);for(int j=0;j<8;j++)b[i+j]=(c>>j)&1;}
 ifstream sw("wall512.bin",ios::binary);
 if(sw){for(int i=0;i<5501750;i++){
   char a[64];sw.read(a,64);assert(sw);assert((a[0]&1)==b[i]);
 }}
 vector<int>z(N);
 int best=0,k=0;
 for(int i=1,l=0,r=0;i<N;i++){
  if(i<r)z[i]=min(z[i-l],r-i);
  while(i+z[i]<N && b[N-1-z[i]]==b[N-1-z[i]-i])z[i]++;
  if(i+z[i]>r)l=i,r=i+z[i];
  if(best<z[i])best=z[i],k=i;
 }
 cout<<"N "<<N<<" longest duplicated suffix "<<best<<" shift "<<k<<" M+q >= "<<N-best<<endl;
 for(int n:{5501750,9000000}){
  // Lexicographically sort by 512 observations, zeros padded, then direct full comparisons.
  vector<array<uint64_t,8>> r(n);
  array<uint64_t,8> w{};
  for(int i=min(n+512,N)-1;i>=0;i--){
   for(int j=7;j>=0;j--)w[j]=(w[j]>>1)|((j?w[j-1]:uint64_t(b[i]))<<63);
   if(i<n)r[i]=w;
  }
  vector<int>o(n);iota(o.begin(),o.end(),0);
  sort(o.begin(),o.end(),[&](int i,int j){return r[i]<r[j];});
  int m=-1,I=-1,J=-1;
  for(int h=1;h<n;h++){
    int i=o[h-1],j=o[h],a=0;
    while(max(i,j)+a<N && b[i+a]==b[j+a])a++;
    assert(a<512 && max(i,j)+a<N);
    if(a>m)m=a,I=i,J=j;
  }
  cout<<"starts "<<n<<" pairs "<<1LL*n*(n-1)/2<<" max agreement "<<m<<" at "<<I<<" "<<J<<endl;
 }
}
