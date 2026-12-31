#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct State{U a,b;};
const U mask=0xFFFFFFF;
inline U val(State s,int n){return s.a&1ULL<<n?0:s.b&1ULL<<n?2:1;}
inline State add(State s,int n,int v){s.a|=U(v==0)<<n;s.b|=U(v==2)<<n;return s;}
inline State go(State s,int n,int x,int y){
 s=add(add(s,n,x),n+1,y);
 unsigned long long a=(uint64_t(s.a)<<12)|0b111000011000,b=(uint64_t(s.b)<<12)|0b000001100001;
 for(int k=0;k<7;k++){unsigned long long c=~(a|b);b=a&((a<<1)^(a>>1));a=c;}
 return {U(a>>10)&((1ULL<<n)-1),U(b>>10)&((1ULL<<n)-1)};
}
using E=pair<int,int>;
void certify(string pat,bool finite){
 vector<State>A;
 vector<E>edges;
 for(int i=0;i<(int)pat.size();i++){
   A.push_back(add({0,0},0,pat[i]-'0'));
   edges.emplace_back(i,(i+1)%pat.size());
 }
 int limit=-1,peak=0; vector<int> cap(A.size(),0);
 for(int n=2;n<=47;n++){
 vector<State>B;
 for(auto s:A)for(int i=0;i<3;i++)B.push_back(add(s,n-1,i));
 vector<E> f;
 for(auto [x,y]:edges){
  for(int i=0;i<3;i++){
  int bits=0;
  for(int z=0;z<9;z++){
   State s=go(B[x*3+i],n,z%3,z/3);
   if((s.a&((1ULL<<(n-1))-1))==A[y].a&&(s.b&((1ULL<<(n-1))-1))==A[y].b)bits|=1ULL<<val(s,n-1);
  }
  for(int j=0;j<3;j++)if(bits&(1ULL<<j))f.emplace_back(x*3+i,y*3+j);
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
 vector<int> bounds(K);
 if(finite)for(int i=0;i<K;i++) bounds[i]=cap.at(i/3);
 if(finite){
    vector<int> in(K),q;
    for(auto [x,y]:f)in[y]++;
    for(int i=0;i<K;i++)if(!in[i])q.push_back(i);
    for(int i=0;i<(int)q.size();i++){
      int x=q[i];limit=max(limit,bounds[x]);
      for(int k=head[x];k<head[x+1];k++){
        int y=target[k];
        bounds[y]=max(bounds[y],bounds[x]+1);
        if(!--in[y])q.push_back(y);
      }
    }
    f.erase(remove_if(f.begin(),f.end(),[&](auto e){return !in[e.first];}),f.end());
    cap.clear();
    for(int i=0;i<K;i++)if(in[i])cap.push_back(bounds[i]);
    for(auto [x,y]:f)deg[y]++;
 } else{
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
 }
 A.clear();edges.clear();
 for(int i=0;i<B.size();i++)if(deg[i]){id[i]=A.size();A.push_back(B[i]);}
 for(auto [x,y]:f)edges.emplace_back(id[x],id[y]);
 peak=max(peak,int(A.size()));
 if(A.empty()){cout<<pat<<" "<<n<<" "<<(finite?limit+1:0)<<" "<<peak<<endl;return;}
 if(A.size()>500000)break;
 }
 cout<<pat<<" ? "<<peak<<endl;
}
int main(){
 certify("21",true);certify("211",true);string s;while(cin>>s)certify(s,false);
}
