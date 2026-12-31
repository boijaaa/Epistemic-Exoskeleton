#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2); ifstream f(argv[1],ios::binary|ios::ate);assert(f); int n=f.tellg()/8-2; f.seekg(0);vector<uint64_t>a(n+2);f.read((char*)a.data(),8*(n+2)); assert(f);
 auto J=[&](int t,int i){return ((a[t]>>i)&3)==3;};
 auto c=[&](int t,int i){return ((a[t]>>i)&1)?0:((a[t+1]>>i)&1)?1:2;};
 bool ref[256][64]={}; vector<int> v(512);for(int i=2;i<512;i++)v[i]=1-(i%2);
 for(int t=0;t<256;t++){
  for(int i=0;i<64;i++)ref[t][i]=!v[i]&&!v[i+1];
  vector<int>w(v);w[0]=1-v[0];for(int i=1;i<511;i++)w[i]=v[i]?v[i]-1:1+((v[i-1]==0)^(v[i+1]==0));
  v.swap(w);
 }
 long long matches=0; int k=0,maxN=0,best=0,amb=0,prior[64]={};
 for(int t=1;t+6<=n;t+=2){
  if(!J(t,0)||!J(t+3,1)||!J(t+6,2))continue;
  int N=2;
  while(t+3*(N+1)<=n&&J(t+3*(N+1),N+1)){N++;assert(N<30);}
  assert(t+3*(N+1)<=n);
  int m=0;
  while(c(t+6,4+2*m)==1&&c(t+6,5+2*m)==0){m++; assert(m<29);}
  bool anomaly=c(t+6,4+2*m)==1&&c(t+6,5+2*m)==2;amb+=anomaly;
  assert(N>=m+2 && ((N==m+2)==!anomaly));
  assert(t>=5*(N/2)+5);
  for(int j=1;j<=N;j++){
   assert(prior[j]==0||t-prior[j]>=2*j+2);prior[j]=t;
   for(int h=1;h<=2*j+1;h++)assert(((a[t+3*j-h]>>j)&1)==(h>=3&&h%2));
  }
  for(int j=0;j<=N;j++)for(int u=3*j;u<=5*N+1-2*j;u++){
   assert(t+u<=n && J(t+u,j)==ref[u][j]);matches++;
  }
  k++;if(N>maxN){best=t;maxN=N;}
 }
 cout<<"Nmax "<<maxN<<" t "<<best<<" starts "<<k<<" anomalies "<<amb<<" triangle checks "<<matches<<endl;
}
