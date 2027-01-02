#include "../closure/core12.h"
int main(int argc,char **argv){
 if(argc!=3)return 1;
 int lo=atoi(argv[1]),hi=atoi(argv[2]),id=0,e;
 light.init(5);
 while(readable(e)){
   ++id;
   if(id<lo) continue;
   if(id>hi) break;
   if(!t.unique(P,7))throw runtime_error("nonrigid input");
   sort(P.begin(),P.begin()+7,[](auto&a,auto&b){return n1(a)<n1(b);});
   swap(P[2],P[6]);swap(P[3],P[5]);
   vector<Row> rows;
   light.compatible(P,7,rows);
   cout<<"#"<<id<<' '<<rows.size()<<'\n';
   for(auto &r:rows)if(good(7,r))cout<<sr(r)<<'\n';
   cout<<flush;
 }
}
