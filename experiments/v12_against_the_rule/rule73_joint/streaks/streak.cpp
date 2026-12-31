// C++17. Direct binary rule 73. Save x=0..63 for all times in memory.
// On odd starts check simultaneous rings. On even starts check a diagonal.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <string>
#include <cstdint>
using namespace std;
using U=uint64_t;

vector<U> direct(int N){
  vector<U> cells(N/64+8),other(cells),trace(N+1); cells[0]=1;
  for(int t=0;t<=N;t++){
    trace[t]=cells[0];
    if(t==N)break;
    // For the right half, the origin is a mirror. At t+1 retain the
    // cone of positions that could still affect x<=63 by t=N.
    int end=min(t+1,N-t+62)/64;
    cells[end+1]=(t&1)?~U(0):0;
    U *a=cells.data(),*b=other.data();
    for(int j=0;j<=end;j++){
      U c=a[j],l=(c<<1)|(j==0?((c>>1)&1):(a[j-1]>>63)),r=(c>>1)|(a[j+1]<<63);
      b[j]=((l^r)&c)|~(l|r|c);
    }
    other[end+1]=(t&1)?0:~U(0);
    cells.swap(other);
  }
  return trace;
}

int main(int argc,char **argv){
  int N=argc>1?stoi(argv[1]):100000;
  assert(N>=3 && N<=200000000);
  vector<U> word=direct(N);
  auto fire=[&](int i,int t){
    assert(0<=i&&i<=31&&0<=t&&t<=N);
    return int(1^((word[t]>>(2*i))&1));
  };
  int h[2][64]={},total[2]={},partial[2]={},hi[2]={-1,-1},best[2]={};
  int last=0;
  cout<<"records: parity,start,last_ring,run,criterion,first_stop\n";
  for(int t=0;t<=N;t++){
    assert(fire(0,t)==(t&1));
    if(!fire(1,t))continue;
    if(t)assert(t-last==2||t-last==3);
    bool start=t==0||t-last==3;last=t;
    int p=t&1;
    int k=0;
    while(t+2*k+2<=N && fire(1,t+2*k+2))k++;
    bool cens=t+2*k+2>N;
    int q=0,limit=(N-t)/2;
    if(p){
      while(q<limit&&fire(q+2,t))q++;
    }else{
      while(q<limit){
        int j=2+q/2;
        if(fire(j,t+q/2+(q&1))!=(q&1))break;
        ++q;
      }
    }
    assert(q==k); total[p]++;
    if(cens)partial[p]++;
    if(!start)continue;
    if(cens){
      cout<<"partial_start "<<t<<" "<<k<<"\n";
      continue;
    }
    h[p][k]++;
    if(k>hi[p]){
      hi[p]=k;best[p]=t;
      cout<<p<<","<<t<<","<<t+2*k<<","<<k<<",";
      if(p)cout<<"H("<<k+1<<"),R_"<<k+2<<"("<<t<<")=0";
      else {
        cout<<"D("<<1+k/2<<"),";
        if(k&1)cout<<"R_"<<2+k/2<<"("<<t+1+k/2<<")=0";
        else cout<<"R_"<<2+k/2<<"("<<t+k/2<<")=1";
      }
      cout<<"\n";
    }
  }
  cout<<"all_starts even odd "<<total[0]<<" "<<total[1]<<"\n";
  cout<<"censored_suffixes even odd "<<partial[0]<<" "<<partial[1]<<"\n";
  cout<<"complete_runs: length,even,odd\n";
  for(int k=0;k<=max(hi[0],hi[1]);k++)cout<<k<<","<<h[0][k]<<","<<h[1][k]<<"\n";
  for(int p=0;p<2;p++){
    cout<<"best "<<p<<" "<<best[p]<<" "<<hi[p]<<"\n";
    for(int j=0;j<=hi[p]/2+2&&best[p]+j<=N;j++){
      cout<<best[p]+j<<",";
      for(int x=0;x<=31;x++)cout<<fire(x,best[p]+j);
      cout<<"\n";
    }
  }
}
