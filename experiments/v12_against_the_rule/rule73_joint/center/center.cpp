// C++17. Test each eventually periodic first clock, without assuming
// a common temporal period at the other clocks. Classification is one-sided.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <fstream>
#include <numeric>
#include <map>
#include <string>
#include <vector>
using namespace std;
constexpr int W=14, cap=5000;
struct Edge{int a,b,r;}; // r=2 unrestricted, otherwise required firing bit on right
struct Node{int phase,ring,first;};
using Word=string;
struct Step{string y;int width,d;};
Step infer(const Word &L,const Word &X){
 int p=X.size();
 vector<Node> v;
 vector<Edge> g;
 for(int t=0;t<p;t++){
  v.push_back({t,X[t]-'0',-1});
  g.push_back({t,(t+1)%p,X[t]=='1'?int((L[t]-'0')^(X[(t+2)%p]=='0')):2});
 }
 int D=0;
 for(int k=1;k<=W;k++){
  vector<Node> u;
  vector<Edge> f;
  for(auto a:v)for(int w=0;w<3;w++)
   u.push_back({a.phase,int(w==0),k==1?int(w==0):a.first});
  for(auto e:g){
   int a=e.a*3,b=e.b*3;
   if(e.r!=1){ f.push_back({a+1,b,2}); f.push_back({a+2,b+1,2}); }
   if(e.r!=0){ f.push_back({a,b+1,v[e.a].ring}); f.push_back({a,b+2,1-v[e.a].ring}); }
  }
  vector<int> key(u.size());
  // Trim states with no infinite future. Then each source removal
  // costs at most one time step of the available tail.
  for(int pass=0;pass<2;pass++)for(;;){
   fill(key.begin(),key.end(),0);
   for(auto e:f)key[pass?e.b:e.a]=1;
   int j=0;
   for(auto e:f)if(key[pass?e.a:e.b])f[j++]=e;
   if(j==(int)f.size())break;
   f.resize(j);
   if(f.empty())return {"!",k,D};
   if(pass)++D;
  }
  v.clear();g.clear();fill(key.begin(),key.end(),-1);
  string Y(p,'?');bool multi=false;
  for(auto e:f){
   if(key[e.a]!=-1)continue;
   auto z=u[e.a];
   if(Y[z.phase]!='?' && Y[z.phase]-'0'!=z.first)multi=true;
   Y[z.phase]='0'+z.first;
   key[e.a]=v.size();v.push_back(z);
  }
  assert(Y.find('?')==string::npos);
  if(!multi)return {Y,k,D};
  if((int)v.size()>cap)return {"?",k,D};
  for(auto e:f){
   assert(key[e.b]!=-1);g.push_back({key[e.a],key[e.b],e.r});
  }
 }
 return {"?",W,D};
}
// Tighten the delay for the exceptional slow cycles. Keep the whole strip;
// only sinks are deleted, so transient paths from arbitrary starts remain.
int tight(const Word& L,const Word& X,const Word& Y,int w,int start,int bound){
 if(w>10)return bound;
 int p=X.size();vector<Edge> g;
 for(int t=0;t<p;t++)
  g.push_back({t,(t+1)%p,X[t]=='1'?int((L[t]-'0')^(X[(t+2)%p]=='0')):2});
 int M=1;
 for(int k=1;k<=w;k++){
  vector<Edge> f;
  for(auto e:g){
   int a=e.a*3,b=e.b*3,q=k==1?X[e.a]-'0':int(e.a%3==0);
   if(e.r!=1){ f.push_back({a+1,b,2});f.push_back({a+2,b+1,2}); }
   if(e.r!=0){ f.push_back({a,b+1,q});f.push_back({a,b+2,1-q}); }
  }
  M*=3;vector<int> key(p*M);
  for(;;){
   fill(key.begin(),key.end(),0);
   for(auto e:f)key[e.a]=1;
   int j=0;for(auto e:f)if(key[e.b])f[j++]=e;
   if(j==(int)f.size())break;
   f.resize(j);
  }
  g.swap(f);
 }
 vector<int> S(M,1),next(M);
 int delay=0;
 for(int t=0;t<bound;t++){
  int h=(start+t)%p;
  fill(next.begin(),next.end(),0);
  for(auto e:g)if(e.a/M==h && S[e.a%M]){
   if((e.a%M/(M/3)==0)!=(Y[h]=='1'))delay=t+1;
   next[e.b%M]=1;
  }
  S.swap(next);
 }
 return delay;
}
struct Result{string reason;int depth,width,span,delay;};
Result check(const string &first){
 int p=first.size(); string c(p,'0');
 for(int i=1;i<p;i+=2)c[i]='1';
 vector<string> cols={c,first};vector<Step> steps;
 map<pair<string,string>,int> seen;
 int widest=0;
 for(int j=0;;j++){
  pair<string,string> pairj={cols[j],cols[j+1]};
  if(seen.count(pairj)){
   int i=seen[pairj],h=j-i,D=0;
   for(int k=i;k<j;k++)D+=steps[k].d;
   int span=h;
   if(2*D>=7*h){
    // At cycle entry one can choose any sufficiently late start phase.
    vector<int> done(p,-1);
    int t=0;
    while(done[t%p]==-1){
     done[t%p]=t;
     for(int k=i;k<j;k++)t+=tight(cols[k],cols[k+1],cols[k+2],steps[k].width,t%p,steps[k].d);
    }
    D=t-done[t%p];
    span=h*count_if(done.begin(),done.end(),[&](int r){return r>=done[t%p];});
   }
   if(2*D>=7*span)return {"slow",j,widest,span,D};
   // Check the three forced bits at all wall phases. Even time shifts
   // account for the choice of representative with center firing on odd steps.
   auto bit=[&](int k,int t){return cols[i+(k-i)%h][t%p]-'0';};
   for(int off=0;off<p;off+=2){
    bool ok=true;
    for(int m=i+2;m<i+2+lcm(h,p);m++){
     int t=7*m+3+off;
     if(bit(2*m-2,t)||!bit(2*m-1,t)||!bit(2*m,t)){ok=false;break;}
    }
    if(ok)return {"fits",j,widest,span,D};
   }
   return {"wall",j,widest,span,D};
  }
  if(j>=500)return {"limit",j,widest,0,0};
  seen[pairj]=j;
  Step s=infer(cols[j],cols[j+1]);widest=max(widest,s.width);
  if(s.y=="!")return {"impossible",j+1,widest,0,0};
  if(s.y=="?")return {"ambiguous",j+1,widest,0,0};
  steps.push_back(s);cols.push_back(s.y);
 }
}
static ofstream detail;
static map<string,int> counts;
void enumerate(string x,int n){
 if((int)x.size()<n){
  if(n-(int)x.size()>=2)enumerate(x+"10",n);
  if(n-(int)x.size()>=3)enumerate(x+"100",n);
  return;
 }
 string xx=x+x;
 if(xx.find(x,1)<size_t(n))return;
 for(int i=1;i<n;i++)if(xx.compare(i,n,x)>0)return; // largest rotation per necklace
 if(n%2)x+=x;
 for(int k=0;k<(n%2?1:2);k++){
  string y=x.substr(k)+x.substr(0,k);
  auto a=check(y);counts[a.reason]++;
  if(a.reason!="impossible")
   detail<<n<<","<<y<<","<<a.reason<<","<<a.depth<<","<<a.width<<","<<a.span<<","<<a.delay<<"\n";
 }
}
int main(int argc,char**argv){
 int m=argc>=2?stoi(argv[1]):40;
 detail.open("cases.csv");
 detail<<"least_period,first_clock,status,pairs,lookahead,spatial_span,time_delay\n";
 cout<<"least_period,classes,impossible,wall,ambiguous,slow,fits,limit\n";
 for(int n=1;n<=m;n++){
  counts.clear();enumerate("",n);int total=0;for(auto a:counts)total+=a.second;
  cout<<n<<","<<total;
  for(string a:{"impossible","wall","ambiguous","slow","fits","limit"})cout<<","<<counts[a];
  cout<<endl;
 }
}
