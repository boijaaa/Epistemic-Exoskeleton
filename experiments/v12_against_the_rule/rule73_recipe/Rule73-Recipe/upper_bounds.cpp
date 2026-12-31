// Input: packed uint64_t f(0),...,f(M+1), from run.cpp. Checked at centers.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <iostream>
#include <algorithm>
using U=uint64_t;
int main(int argc,char** argv){
 assert(argc==2); FILE* fp=fopen(argv[1],"rb"); assert(fp); fseek(fp,0,SEEK_END);
 long bytes=ftell(fp); assert(bytes%8==0&&bytes>=8*32); rewind(fp); int M=bytes/8-2;
 std::vector<U> f(M+2); auto got=fread(f.data(),8,M+2,fp); assert(got==f.size()); fclose(fp);
 auto F=[&](int t,int i){return t>=0&&t<=M&&(f[t]>>i&1);};
 auto J=[&](int t,int i){return t>=0&&t<=M&&((f[t]>>i&3)==3);};
 // T: center endpoint. n: number of transfers.
 for(int dir:{1,-1}){
  int first[63]={},last[63]={},num[63]={},gap[63]={};
  int maxn=0;
  for(int T=1;T<=M;T+=2)if(J(T,0)){
   for(int n=1;n<=62&&J(T+dir*3*n,n);n++){
    int t=dir==1?T:T-3*n;
    // At the nth transfer, read the sequence of earlier required firings.
    int s=t+3*n, i=dir==1?n:1;
    assert(F(s,i));
    for(int h=3;h<=2*n+1;h+=2)assert(F(s-h,i));
    for(int m=1;m<=n/2;m++){
     if(dir==1) assert(t<m+7||t>5*m+6);
     else assert(t<13*m+1-3*n||t>9*m+4-n);
    }
    if(dir==1&&n>=2)assert(t>=5*(n/2)+7);
    if(dir==-1&&n>=5)assert(t>=9*((2*n-5)/4)+5-n);
    if(dir==-1&&n>=5)assert(t>=7*((n+1)/2)+3*(n%2));
    if(!num[n]) first[n]=t;
    else {
      int d=t-last[n]; assert(d>=2*n+4);
      if(gap[n]==0||gap[n]>d)gap[n]=d;
    }
    last[n]=t; num[n]++; maxn=std::max(maxn,n);
   }
  }
  std::cout<<(dir==1?"out":"in")<<" n count first-launch min-spacing (0 if single)\n";
  for(int n=1;n<=maxn;n++)std::cout<<n<<" "<<num[n]<<" "<<first[n]<<" "<<gap[n]<<"\n";
 }
}
