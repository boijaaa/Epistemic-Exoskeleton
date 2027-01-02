#include "core10.h"
// Count inequivalent complete systems and display failed triangles.
int main(){
 int id=0,e=0;
 light.init(4); set<Multi<10>> classes;
 long long tri=0,bad=0;
 while(readable(e)){
   id++;vector<Row> cs,z;
   light.compatible(P,7,cs);
   for(auto &r:cs)if(good(7,r))z.push_back(r);
   int n=z.size();
   vector<vector<int>>g(n);
   for(int i=0;i<n;i++){
    P[7]=z[i];
    for(int j=0;j<i;j++)if(connected(z[i],z[j])){
     P[8]=z[j];
     if(!t.unique(P,9))continue;
     for(int k:g[i])if(binary_search(g[j].begin(),g[j].end(),k)){
        tri++;P[9]=z[k];
        if(t.unique(P,10)){
          auto H=canonize(P);
          classes.insert(H);
        }else{
          bad++;cerr<<"#"<<id<<"\n";
          for(auto &r:P)cerr<<sr(r)<<"\n";
          cerr<<endl;
        }
     }
     g[i].push_back(j);
    }
   }
 }
 for(auto &H:classes)show(H);
 cerr<<"triangles "<<tri<<" failed "<<bad<<" unique systems "<<classes.size()<<endl;
}
