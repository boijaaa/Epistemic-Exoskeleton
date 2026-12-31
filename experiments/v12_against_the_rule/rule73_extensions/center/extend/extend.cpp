// Given the eventually periodic histories of two neighboring clocks,
// extend by up to WIDTH sites. Keep only edges inside recurrent components.
// Bounds affect only the number of unclassified words, never an exclusion.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions are required
#endif
int WIDTH=64,CAP=10000;
struct Node{int phase,first,last;};
struct Edge{int a,b,req;};
struct Strip{
 int q;
 vector<Node> v;
 vector<Edge> e;
 Strip(const string&L,const string&X):q(X.size()){
  for(int t=0;t<q;t++){
   int x=X[t]-'0';
   v.push_back({t,-1,x});
   e.push_back({t,(t+1)%q,x?(L[t]-'0')^(X[(t+2)%q]=='0'):2});
  }
 }
 void advance(){
  int n=3*v.size();
  vector<Edge> f;
  f.reserve(3*e.size());
  for(auto z:e){
   int i=3*z.a,j=3*z.b;
   if(z.req!=1){f.push_back({i+1,j,2});f.push_back({i+2,j+1,2});}
   if(z.req!=0){f.push_back({i,j+1,v[z.a].last});f.push_back({i,j+2,1-v[z.a].last});}
  }
  // Iterative Kosaraju algorithm.
  vector<int> s(n+1),r(n+1);
  for(auto z:f)s[z.a+1]++,r[z.b+1]++;
  partial_sum(s.begin(),s.end(),s.begin());partial_sum(r.begin(),r.end(),r.begin());
  vector<int> next=s,prev=r,go(f.size()),back(f.size());
  for(auto z:f){go[next[z.a]++]=z.b;back[prev[z.b]++]=z.a;}
  vector<int> stack,order,comp(n,-1);
  for(int i=0;i<n;i++)if(comp[i]<0){
   stack.push_back(i);comp[i]=0;
   while(!stack.empty()){
    int a=stack.back();
    if(next[a]==s[a]){order.push_back(a);stack.pop_back();continue;}
    int b=go[--next[a]];
    if(comp[b]<0){comp[b]=0;stack.push_back(b);}
   }
  }
  int id=0;
  while(!order.empty()){
   int a=order.back();order.pop_back();
   if(comp[a])continue;
   comp[a]=++id;stack.push_back(a);
   while(!stack.empty()){
    a=stack.back();stack.pop_back();
    for(int j=r[a];j<r[a+1];j++){
     int b=back[j];
     if(!comp[b]){comp[b]=id;stack.push_back(b);}
    }
   }
  }
  vector<Node> u;vector<int> key(n,-1);
  auto idx=[&](int i)->int{
   if(key[i]<0){
    auto a=v[i/3];int x=(i%3==0);
    key[i]=u.size();u.push_back({a.phase,a.first<0?x:a.first,x});
   }
   return key[i];
  };
  e.clear();
  for(auto z:f)if(comp[z.a]==comp[z.b])e.push_back({idx(z.a),idx(z.b),z.req});
  v.swap(u);
 }
};
int main(int argc,char**argv){
 if(argc>1)WIDTH=stoi(argv[1]);
 if(argc>2)CAP=stoi(argv[2]);
 string first;
 while(cin>>first){
  int q=first.size(),width=0,depth=0,mx=0;
  assert(q%2==0 && q>=2 && first.find_first_not_of("01")==string::npos);
  string L(q,'0'),X=first;
  for(int j=1;j<q;j+=2)L[j]='1';
  set<pair<string,string>> seen;
  string result="limit";
  for(;depth<500;){
   if(!seen.emplace(L,X).second){result="cycle";break;}
   depth++;
   Strip b(L,X);
   bool forced=false;
   for(int k=1;k<=WIDTH;k++){
    b.advance();width=max(width,k);mx=max(mx,int(b.v.size()));
    if(b.e.empty()){result="empty";break;}
    string Y(q,'?');bool unique=true;
    for(auto a:b.v){
     if(Y[a.phase]!='?'&&Y[a.phase]-'0'!=a.first){unique=false;break;}
     Y[a.phase]='0'+a.first;
    }
    if(unique){
     assert(Y.find('?')==string::npos);
     L=X;X=Y;forced=true;break;
    }
    if(int(b.v.size())>CAP)break;
   }
   if(!forced)break;
  }
  cout<<first<<","<<result<<","<<depth<<","<<width<<","<<mx<<endl;
 }
}
