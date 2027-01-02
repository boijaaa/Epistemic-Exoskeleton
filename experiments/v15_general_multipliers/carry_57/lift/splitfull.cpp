#include "core12.h"
int id=0;
vector<Row> variants[7]; long long cnt[8]={};
void rec(int d){
 if(d==7){Multi<7>H;copy_n(P.begin(),7,H.begin());push(H);return;}
 for(auto &r:variants[d]){
   bool ok=true;
   for(int i=0;i<d;i++)if(!connected(P[i],r))ok=false;
   if(!ok)continue;
   P[d]=r;
   if(d>1&&!t.unique(P,d+1))continue;
   cnt[d+1]++;
   rec(d+1);
 }
}
int main(){
  int e=0;
  while(readable(e)){
   id++;
   for(int i=0;i<7;i++){
      auto r=P[i];variants[i].clear();
      for(int j=0;j<5;j++){
         M g=r[j];for(int s=g;;s=(s-1)&g){
            Row q=r;
            q[j]=1024|s; q[5]=2048|(g^s);
            if(!(q[0]&1))swap(q[0],q[5]);
            variants[i].push_back(q);
            if(!s)break;
         }
      }
   }
   sort(variants,variants+7,[](auto &a,auto&b){return a.size()<b.size();});
   rec(0);
   if(id%10==1){
     cerr<<id<<" ";for(auto c:cnt)cerr<<c<<" ";cerr<<" new "<<done.size()<<" t "<<clock()/1e6<<endl;
   }
  }
  cerr<<"end "<<id<<" ";for(auto c:cnt)cerr<<c<<" ";cerr<<" new "<<done.size()<<" t "<<clock()/1e6<<endl;
}
