#include "core10.h"
int main(){
  int e=0,id=0;
  light.init(4);long long count=0;
  while(readable(e)){
    id++;
    vector<Row>cs,z;light.compatible(P,7,cs);
    for(auto &r:cs)if(good(7,r))z.push_back(r);
    int v=z.size(),e2=0,e3=0,suc=0;
    vector<vector<int>>g(v);
    for(int i=0;i<v;i++){
      P[7]=z[i];
      for(int j=0;j<i;j++)if(connected(z[i],z[j])){
        P[8]=z[j];if(!t.unique(P,9))continue;e2++;
        for(int k:g[i])if(binary_search(g[j].begin(),g[j].end(),k)){
           e3++;P[9]=z[k];
           if(t.unique(P,10)){if(!suc){cout<<"#"<<id<<endl;show(P);}suc++;}
        }
        g[i].push_back(j);
      }
    }
    int x=0,y=0;
    if(!z.empty())for(M b:z[0])if(b){
       int k=0;while(k<z.size()&&find(z[k].begin(),z[k].end(),b)!=z[k].end())k++;
       if(k==z.size()){x=b;y=b;break;}
       for(M c:z[k])if(c){
          bool cover=true;for(auto&r:z)if(find(r.begin(),r.end(),b)==r.end()&&find(r.begin(),r.end(),c)==r.end()){cover=false;break;}
          if(cover){x=b;y=c;break;}
       }
       if(x)break;
    }
    int pm=0;for(int j=0;j<7;j++)pm+=!n1(P[j]);
    cerr<<id<<" pm "<<pm<<" v "<<v<<" e "<<e2<<" t "<<e3<<" suc "<<suc<<" B "<<x<<" C "<<y<<" time "<<clock()/1e6<<endl;
  }
}
