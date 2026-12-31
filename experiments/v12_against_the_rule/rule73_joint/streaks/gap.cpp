// Over-approximate the clock rows reachable from the single seed.
// State: ternary wait vector w_1...w_L, phase t mod 2.
// The next outside clock is left completely free on each step.
#include <vector>
#include <array>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std;
int main(int argc,char**argv){
int L=argc>1?atoi(argv[1]):11;
assert(L>=2&&L<=16);
int M=1;
for(int i=0;i<L;i++)M*=3;
vector<int> q(1,0),edge(2*M,-1);
int p=M/3;
for(size_t i=0;i<q.size();i++){
 int a=q[i];
 int s=a/2,l=a%2,r=0;
 for(int j=0,b=1;j<L;j++,b*=3){
  int v=s%3;s/=3;
  int right=(j<L-1&&s%3==0);
  int w=v?v-1:1+(j==L-1?0:l^right);
  r+=b*w;l=!v;
 }
 auto visit=[&](int x){if(x!=0&&edge[x]==-1){q.push_back(x);edge[x]=-2;}};
 int c=r*2+1-a%2;edge[a]=c;visit(c);if(l)visit(c+2*p);
}
cout<<"width "<<L<<" vertices "<<q.size()<<"\n";
vector<int> seen(2*M,-1);
for(int parity=0;parity<=1;parity++){
 vector<int> active,next;
 for(int a:q)if(a%2!=parity&&(a/2)%3==0&&(edge[a]/2)%3==2)active.push_back(a);
 // begin exactly 3 steps after a firing followed by a 3-gap.
 int cur=parity*2000;
 auto step=[&](bool need2){
  ++cur;next.clear();
  auto add=[&](int b){if(seen[b]!=cur){next.push_back(b);seen[b]=cur;}};
  for(int a:active){
   int b=edge[a];if(need2&&(b/2)%3!=1)continue;
   add(b);if(a/2<p)add(b+2*p);
  }
  swap(active,next);
 };
 step(false);step(false);step(false);
 cout<<"parity "<<parity<<" missing";
 for(int k=0;k<=120;k++){
  bool stop=false;
  for(int a:active){assert((a/2)%3==0);if((edge[a]/2)%3==2){stop=true;break;}}
  if(!stop)cout<<" "<<k;
  step(true);step(false);
 }
 cout<<"\n";
}
}
