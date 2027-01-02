#include "core12.h"
int main(int argc,char **argv){
  set<Multi<7>> seen;
  int e,n=0,o=0;
  while(readable(e)){
    Multi<7> v;
    copy_n(P.begin(),7,v.begin());v=canonize(v);
    if(n<3950) {if(!seen.insert(v).second) throw 1;}
    else if(seen.count(v))o++;
    else {cout<<"#"<<n-3949<<endl;for(auto a:v)cout<<sr(a)<<endl;cout<<endl;}
    n++;
  }
  cerr<<"total "<<n-3950<<" overlap "<<o<<" new "<<n-3950-o<<endl;
}
