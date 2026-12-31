#include<bits/stdc++.h>
using namespace std;
using U=__uint128_t;
struct State{U a,b;};
const U mask=0xFFFFFFF;
inline U val(State s,int n){return s.a&U(1)<<n?0:s.b&U(1)<<n?2:1;}
inline State add(State s,int n,int v){s.a|=U(v==0)<<n;s.b|=U(v==2)<<n;return s;}
inline State go(State s,int n,int x,int y){
 s=add(add(s,n,x),n+1,y);
 U a=(U(s.a)<<12)|0b111000011000,b=(U(s.b)<<12)|0b000001100001;
 for(int k=0;k<7;k++){U c=~(a|b);b=a&((a<<1)^(a>>1));a=c;}
 return {U(a>>10)&((U(1)<<n)-1),U(b>>10)&((U(1)<<n)-1)};
}
using E=pair<int,int>;
void certify(string pat){
 vector<State>A;
 vector<E>edges;
 for(int i=0;i<(int)pat.size();i++){
   State s{0,0};string w; cin>>w;for(int i=0;i<w.size();i++)s=add(s,i,w[i]-'0');A.push_back(s);
   edges.emplace_back(i,(i+1)%pat.size());
 }
 int peak=0;
 for(int n=26;n<=56;n++){
 vector<State>B;
 for(auto s:A)for(int i=0;i<3;i++)B.push_back(add(s,n-1,i));
 vector<E> f;
 for(auto [x,y]:edges){
  for(int i=0;i<3;i++){
  int bits=0;
  for(int z=0;z<9;z++){
   State s=go(B[x*3+i],n,z%3,z/3);
   if((s.a&((U(1)<<(n-1))-1))==A[y].a&&(s.b&((U(1)<<(n-1))-1))==A[y].b)bits|=U(1)<<val(s,n-1);
  }
  for(int j=0;j<3;j++)if(bits&(U(1)<<j))f.emplace_back(x*3+i,y*3+j);
  }
 }

 vector<int>deg(B.size()),id(B.size());{
 int K=B.size();
 vector<int>head(K+1),target(f.size());
 for(auto [x,y]:f)head[x+1]++;
 for(int i=0;i<K;i++)head[i+1]+=head[i];
 for(auto [x,y]:f)target[--head[x+1]]=y;
 for(int i=0;i<K;i++)head[i]=head[i+1];head[K]=f.size();
 vector<int>order(K),low(K),comp(K,-1),stack;
 int now=0;
 auto dfs=[&](auto& visit,int i)->void{
    order[i]=low[i]=++now;stack.push_back(i);
    for(int k=head[i];k<head[i+1];k++){
     int y=target[k];if(!order[y])visit(visit,y);if(comp[y]==-1)low[i]=min(low[i],low[y]);
    }
    if(low[i]==order[i]){
     int x;
     do{x=stack.back();stack.pop_back();comp[x]=i;}while(x!=i);
    }
 };
 for(int i=0;i<K;i++)if(!order[i])dfs(dfs,i);
 f.erase(remove_if(f.begin(),f.end(),[&](auto e){return comp[e.first]!=comp[e.second];}),f.end());
 for(auto [x,y]:f)deg[x]++;
 }
 A.clear();edges.clear();
 for(int i=0;i<B.size();i++)if(deg[i]){id[i]=A.size();A.push_back(B[i]);}
 for(auto [x,y]:f)edges.emplace_back(id[x],id[y]);
 peak=max(peak,int(A.size()));
 if(A.empty()){cout<<pat.substr(0,pat.size()/15)<<" "<<n<<" "<<peak<<endl;return;}
 if(A.size()>((pat.size()==240 || pat.size()==180)?24000:12000))break;
 }
 cout<<pat.substr(0,pat.size()/15)<<" ? "<<peak<<endl;
}
int main(){
 string s;while(cin>>s)certify(s);
}
