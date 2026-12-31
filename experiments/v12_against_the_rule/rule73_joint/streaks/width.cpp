// No cutoff in time. Each graph has the exact set of states reachable from
// the single seed for a finite prefix with an arbitrary external neighbor.
// Node IDs compress reachable prefixes; no hash collisions.
#include <vector>
#include <array>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <cstdlib>
using namespace std;
struct Node {
  int to[2]; // next ID, indexed by outside firing
  int data;  // bit 0 rightmost firing, bit 1 time parity; bits 2..3 first wait
};
vector<Node> extend(const vector<Node>& G,int L) {
  vector<int> ids(3*G.size(),-1),queue;
  queue.reserve(3*G.size());
  vector<Node> H;H.reserve(3*G.size());
  auto get=[&](int u){
    if(ids[u]<0) {ids[u]=int(queue.size());queue.push_back(u);}
    return ids[u];
  };
  get(0); // initial time, new wait 0
  for(size_t i=0;i<queue.size();i++){
    int a=queue[i]/3,b=queue[i]%3;
    Node v=G[a];int y=v.to[b==0];
    Node w;
    w.data=(b==0)|(v.data&2)|(L==1?4*b:v.data&12);
    for(int r=0;r<2;r++){
      int next=b?b-1:1+((v.data&1)^r);
      w.to[r]=get(3*y+next);
    }
    H.push_back(w);
  }
  return H;
}
void test(const vector<Node>& G,int L,int parity,int upper){
  vector<unsigned char> seen(G.size());
  vector<int> A,B;
  for(int i=0;i<int(G.size());i++) {
    if(((G[i].data>>1)&1)==parity||G[i].data>>2)continue;
    if((G[G[i].to[0]].data>>2)==2)A.push_back(i);
  }
  int turn=0;
  auto advance=[&](bool need2){
    B.clear();++turn;
    for(int i:A) {
      Node x=G[i];
      if(need2&&(G[x.to[0]].data>>2)!=1)continue;
      for(int a:x.to)if(seen[a]!=turn){
        seen[a]=turn;B.push_back(a);
      }
    }
    A.swap(B);
  };
  for(int j=0;j<3;j++)advance(false);
  cout<<L<<","<<G.size()<<","<<parity<<",";
  for(int k=0;k<=upper;k++){
    bool stop=false;
    for(int i:A){
      assert((G[i].data>>2)==0);
      if((G[G[i].to[0]].data>>2)==2){stop=true;break;}
    }
    if(!stop)cout<<" "<<k;
    advance(true);advance(false);
  }
  cout<<endl;
}
int main(int argc, char**argv){
  int maxL=argc>1?atoi(argv[1]):13;
  int upper=argc>2?atoi(argv[2]):48;
  assert(2<=maxL&&maxL<=20&&upper>=0&&upper<=120);
  vector<Node> G={{{1,1},0},{{0,0},3}}; // center only
  cout<<"width,states,parity,impossible_count_values"<<endl;
  for(int L=1;L<=maxL;L++){
    G=extend(G,L);
    if(L>=2)for(int p=0;p<=1;p++)test(G,L,p,upper);
  }
}
