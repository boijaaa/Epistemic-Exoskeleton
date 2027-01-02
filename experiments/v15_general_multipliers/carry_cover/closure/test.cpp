#include "core12.h"
pair<int,int>hit(vector<Row>&z){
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
 return {x,y};
}
int main(int argc,char** argv){
 int i=0,e=0;
 light.init(5);
 while(readable(e)){
  i++;if(argc>1&&i<atoi(argv[1]))continue;
  if(!t.unique(P,7))throw 1;
  sort(P.begin(),P.begin()+7,[](Row a,Row b){return n1(a)<n1(b);});
  swap(P[2],P[6]);swap(P[3],P[5]);
  vector<Row>cs;light.compatible(P,7,cs);vector<Row>z;
  for(auto &r:cs)if(good(7,r))z.push_back(r);
  auto a=hit(z);
  int n_pm=0,solitary=0;
  for(int k=0;k<7;k++)n_pm+=!n1(P[k]),solitary+=n1(P[k]);
  cout<<i<<" "<<n_pm<<" "<<solitary<<" "<<cs.size()<<" "<<z.size()<<" "<<a.first<<" "<<a.second<<endl;
  if(!a.first&&!z.empty()){
    cerr<<"UNCOVERED "<<i<<endl;
    vector<Row>light5;
    for(auto &r:z)cerr<<sr(r)<<endl;
    for(int j=0;j<z.size();j++){
      P[7]=z[j];light5.clear();
      for(int k=0;k<j;k++)if(good(8,z[k]))light5.push_back(z[k]);
      for(int k=0;k<light5.size();k++)for(int l=0;l<k;l++){
       P[8]=light5[k];P[9]=light5[l];
       if(t.unique(P,10)){cerr<<"FULL "<<i<<endl;for(auto &r:P)cerr<<sr(r)<<endl;}
      }
    }
  }
 }
}
