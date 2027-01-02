#include "core10.h"
int main(){
  int e=0,id=0;
  set<Multi<6>> seen;
  set<Multi<5>> sub;
  while(readable(e)){
     id++; if(!t.unique(P,7))throw 1;
     for(int i=0;i<7;i++){
        Multi<6>K;int w=0;
        for(int j=0;j<7;j++)if(i!=j)K[w++]=P[j];
        K=canonize(K);
        if(seen.insert(K).second){
          cout<<"#"<<seen.size()<<endl;
          for(auto r:K)cout<<sr(r)<<endl;
          cout<<endl;
        }
        for(int j=0;j<6;j++){Multi<5>X;int k=0;for(int l=0;l<6;l++)if(l!=j)X[k++]=K[l];sub.insert(canonize(X));}
     }
  }
  cerr<<"7->6->5 "<<id<<" "<<seen.size()<<" "<<sub.size()<<endl;
}
