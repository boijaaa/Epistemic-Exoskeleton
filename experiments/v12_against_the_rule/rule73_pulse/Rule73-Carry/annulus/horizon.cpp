#include<bits/stdc++.h>
using namespace std; using W=uint64_t;
int main(int argc,char**argv){
 int n=atoi(argv[1]);assert(n>=100&&n<=100000000&&n%2==0);
 vector<W>a(n/64+10),b(a.size());a[0]=1;
 for(int t=0;t<n;t++){
    int k=(t+1)/64+1;
    W bg=-(W)(t%2);
    a[k]=a[k+1]=bg;
    auto update=[](W l,W m,W r){return ~(l|m|r)|(m&(l^r));};
    b[0]=update((a[0]<<1)|((a[0]>>1)&1),a[0],(a[0]>>1)|(a[1]<<63));
    for(int i=1;i<k;i++)b[i]=update((a[i]<<1)|(a[i-1]>>63),a[i],(a[i]>>1)|(a[i+1]<<63));
    b[k]=~bg;
    a.swap(b);
 }
 auto word=[&](int i)->W{
    if(i>n)return 0;
    int k=i>>6,s=i&63;return (a[k]>>s)|(s?a[k+1]<<(64-s):0);
 };
 int count=0,worst=0,bad=0; uint64_t digest=0;
 for(int L=12;3*L<2*n;L+=12){
   int j=L/2;int end=j+L;
   for(;j<=end;j+=64){
      W d=word(j)^word(j+L);
      if(d && j+__builtin_ctzll(d)<=end){ j+=__builtin_ctzll(d);break;}
   }
   if(j>end){cout<<"missing "<<L<<endl;bad++;}
   else{worst=max(worst,j-L/2); count++;}
 }
 for(int i=0;i<=n/64;i++)digest=digest*1000003+a[i];
 cout<<n<<","<<count<<","<<bad<<","<<worst<<","<<digest<<"\n";
}
