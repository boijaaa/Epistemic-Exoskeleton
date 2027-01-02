#include "core12.h"
int main(){
 int e;
 while(readable(e)){
  if(!t.unique(P,7))throw 1;
  Multi<7> H;copy_n(P.begin(),7,H.begin());push(H);
 }
 pool.init(6);
 set<Multi<6>> seen;
 int id=0;
 for(;id<queue7.size();id++){
   Multi<7>T=queue7[id];
   for(int j=0;j<7;j++){
     int m=0;Multi<6>H;
     for(int i=0;i<7;i++)if(i!=j)H[m++]=T[i];
     H=canonize(H);
     if(!seen.insert(H).second)continue;
     sort(H.begin(),H.end(),[](auto &a,auto &b){return n1(a)<n1(b);});
     copy(H.begin(),H.end(),P.begin());
     vector<Row>cs;pool.compatible(P,6,cs);
     for(auto r:cs)if(good(6,r)){
        Multi<7>K;copy_n(P.begin(),7,K.begin());push(K);
     }
   }
   if(!(id%50))cerr<<id<<" q "<<queue7.size()<<" seen "<<seen.size()<<" t "<<clock()/1e6<<endl;
 }
 cerr<<"end q "<<queue7.size()<<" seen "<<seen.size()<<" t "<<clock()/1e6<<endl;
}
