#include "common.hpp"
const Row A={2049,6,24,96,384,1536},B={3,12,48,192,768,3072};
const char* triples[]={"021436587A9B","021436598A7B","021437685A9B","021437698A5B","021457398A6B","021458793A6B","023517684A9B"};
bool trans(Row p,int x){
 for(auto v:p)if(!(v&x))return false;
 return true;
}
int main(){
  initmega();rows[0]=A;rows[1]=B;
  string ds="0123456789AB";
  long long d=0,tests=0,tri=0,pass=0;
  for(int u=0;u<7;u++){
    Row r{};
    for(int i=0;i<12;i++)r[i/2]|=1<<ds.find(triples[u][i]);
    rows[2]=r;
    assert(test.unique(rows,3));
    vector<Row> candidates;
    for(auto q:six)if(connected(q,A)&&connected(q,B)&&connected(q,r)){
      rows[3]=q;
      if(test.unique(rows,4))candidates.push_back(q);
    }
    cout<<"type "<<u<<" candidates "<<candidates.size()<<endl;
    for(int x=0;x<=4095;x++)if(__builtin_popcount(x)==7&&trans(r,x)&&trans(A,x)&&trans(B,x)){
      vector<Row> H;
      for(auto q:candidates)if(trans(q,x))H.push_back(q);
      cout<<"test "<<x<<" size "<<H.size()<<" time "<<cputime()<<endl;
      d++;
      vector<vector<int>> edges(H.size());
      for(int i=0;i<H.size();i++){
        rows[3]=H[i];
        for(int j=0;j<i;j++)if(connected(H[i],H[j])){
          rows[4]=H[j];tests++;
          if(!test.unique(rows,5))continue;
          for(int k:edges[j])if(binary_search(edges[i].begin(),edges[i].end(),k)){
            rows[5]=H[k];tri++;
            if(test.unique(rows,6)){pass++;cout<<"FOUND "<<u<<" "<<x<<endl;}
          }
          edges[i].push_back(j);
        }
      }
      cout<<"counts "<<d<<" "<<tests<<" "<<tri<<" "<<pass<<" time "<<cputime()<<endl;
    }
  }
  cout<<"DONE "<<d<<" "<<tests<<" "<<tri<<" "<<pass<<" time "<<cputime()<<endl;
}
