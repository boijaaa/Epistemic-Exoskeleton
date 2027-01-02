// Compile with g++ -O3 -march=native -std=c++17 closure.cpp -o closure
// Input: blocks of #header, 7 partitions, blank line. Each partition has the block at 0 first.
// Writes the non-isomorphic members of the closure minus the input set, sorted canonically.
#include "core12.h"
using Five=Multi<5>;
using Seven=Multi<7>;
int shape(Five H){
 int a=0,s=0;
 for(auto &r:H){a+=!n1(r);s+=n1(r);}
 if(a==0)return 0;
 if(a==1&&s<=6)return 1;
 if(a==2&&s<=5)return 2;
 return -1;
}
set<Five> checked,waits;
set<Seven> additions;
void submit(Seven R){
 for(int a=0;a<7;a++)for(int b=0;b<a;b++){
   Five H;int n=0;
   for(int j=0;j<7;j++)if(j!=a&&j!=b)H[n++]=R[j];
   int s=shape(H);if(s<0)continue;
   H=canonize(H);
   if(!checked.count(H))waits.insert(H);
 }
}
void printall(const set<Seven>&z){
 int i=0;for(auto &R:z){cout<<"#"<<++i<<endl;for(auto &r:R)cout<<sr(r)<<endl;cout<<endl;}
}
int main(int argc,char **argv){
 int e=0,i=0;
 while(readable(e)){
   ++i;
   for(int j=0;j<7;j++){
     if(!(P[j][0]&1))throw 1;
     M v=0;for(auto g:P[j]){if(!g||(v&g))throw 1;v|=g;}
     if(v!=4095)throw 1;
   }
   if(!t.unique(P,7))throw 2;
   Seven R;copy_n(P.begin(),7,R.begin());R=canonize(R);
   if(!done.insert(R).second)throw 3;
   submit(R);
 }
 auto initial=done.size();
 cerr<<"initial "<<initial<<" seed5 "<<waits.size()<<" cached "<<checked.size()<<endl;
 pool.init(6);
 while(!waits.empty()){
    Five H=*waits.begin();waits.erase(waits.begin());checked.insert(H);
    sort(H.begin(),H.end(),[](Row a,Row b){return n1(a)<n1(b);});
    copy(H.begin(),H.end(),P.begin());
    vector<Row>cs,z;pool.compatible(P,5,cs);
    for(auto r:cs)if(good(5,r))z.push_back(r);
    for(int i=0;i<z.size();i++)for(int j=0;j<i;j++){
       if(!connected(z[i],z[j]))continue;
       P[5]=z[i];P[6]=z[j];
       if(!t.unique(P,7))continue;
       Seven R;copy_n(P.begin(),7,R.begin());R=canonize(R);
       if(done.insert(R).second){additions.insert(R);submit(R);}
    }
    if(!(checked.size()%100))cerr<<"checked "<<checked.size()<<" queue "<<waits.size()
      <<" new "<<additions.size()<<" time "<<clock()/1e6<<endl;
 }
 int counts[3]={};for(auto &H:checked)counts[shape(H)]++;
 cerr<<"closed "<<done.size()<<" new "<<additions.size()<<" five "<<checked.size()
  <<" by class "<<counts[0]<<" "<<counts[1]<<" "<<counts[2]<<endl;
 printall(additions);
}
