#include "core12.h"
int main(){
  int e=0,id=0;
  light.init(5);
  while(readable(e)){
    id++; if(!t.unique(P,7))throw 1;
    vector<Row>cs,z;light.compatible(P,7,cs);
    sort(P.begin(),P.begin()+7,[](Row a,Row b){return n1(a)<n1(b);});
    swap(P[2],P[6]);swap(P[3],P[5]);
    for(auto &r:cs)if(good(7,r))z.push_back(r);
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
    cout<<id<<" pm "<<pm<<" v "<<z.size()<<" B "<<x<<" C "<<y<<" time "<<clock()/1e6<<endl;
    if(!z.empty()&&!x)throw runtime_error("No two-block cover");
  }
}
