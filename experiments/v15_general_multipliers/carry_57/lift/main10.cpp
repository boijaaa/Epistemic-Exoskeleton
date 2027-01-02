#include "core10.h"
int main(){
  int e;
  while(readable(e)){
    Multi<7> H;copy_n(P.begin(),7,H.begin());
    if(!t.unique(P,7))throw runtime_error("seed unique");
    push(H);
  }
  pool.init(5);long long count=0;
  for(int i=0;i<queue7.size();i++){
   auto H=queue7[i];
   for(int mask=0;mask<128;mask++)if(__builtin_popcount(mask)==5){
    Multi<5> G;int w=0;
    for(int j=0;j<7;j++)if(mask>>j&1)G[w++]=H[j];
    G=canonize(G);
    if(!stairs.insert(G).second)continue;
    sort(G.begin(),G.end(),[](Row a,Row b){return n1(a)<n1(b);});
    copy(G.begin(),G.end(),P.begin());
    vector<Row>cs,z;pool.compatible(P,5,cs);
    for(auto &r:cs)if(good(5,r)){
      for(auto &y:z)if(connected(r,y)){
        P[6]=y;
        if(!t.unique(P,7))continue;
        Multi<7>K;copy_n(P.begin(),7,K.begin());push(K);count++;
      }
      z.push_back(r);
    }
   }
   if(i<12||!(i%10))cerr<<"i "<<i<<" q "<<queue7.size()<<" stairs "<<stairs.size()<<" edges "<<count<<" t "<<clock()/1e6<<endl;
  }
  cerr<<"done "<<queue7.size()<<" t "<<clock()/1e6<<endl;
}
