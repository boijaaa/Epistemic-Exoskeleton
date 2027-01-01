#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
 int n=argc==2?atoi(argv[1]):524288;
 vector<U>a(n/64+5),b(a);a[0]=1;
 for(int t=0;t<=n;t++){
 if(t+1>=1024&&!(t&(t+1))){int z=sqrt(t+1);cerr<<t+1<<" ";for(int i=z-1;i<=2*z+1;i++)cerr<<((a[i/64]>>(i%64))&1);cerr<<endl;}
 if(t>=1024&&!(t&(t-1))){
   int z=sqrt(t);cout<<t<<" ";for(int i=z;i<=2*z;i++)cout<<((a[i/64]>>(i%64))&1);
   cout<<endl;
 }
 U bg=-(U)(t%2);
 for(int j=0;j<=t/64+1;j++){
   U x=a[j],l=x*2|(j?a[j-1]>>63:(x>>1&1)),r=(x>>1)|((j<=t/64?a[j+1]:bg)<<63);
   b[j]=~(l|x|r)|(x&(l^r));}
 b[t/64+2]=~bg;a.swap(b);
 }
}
