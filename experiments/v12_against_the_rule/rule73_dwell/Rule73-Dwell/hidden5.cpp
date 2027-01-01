// Lift a putative periodic y-word to wider windows in steps of two cells.
// Site nearest the wall has bit 0. Each phase has its own state identifiers.
// 'front' holds 11 most inward bits, extended on the right by wall bits if needed.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Node{uint64_t x;int front; int to[8];};
using Stage=vector<vector<Node>>;
constexpr int allowed[]={0,2,3,6,7};
int out2[65536];
void lookup(){
 for(unsigned i=0;i<65536;i++){
   unsigned z=i;
   for(int s=0;s<7;s++)z=~(z|z>>1|z>>2)|(z>>1&(z^z>>2));
   out2[i]=z&3;
 }
}
void grow(Stage& G,int n,string const&w){
 int q=G.size();
 vector<vector<array<int,4>>> inds(q);
 Stage H(q);
 for(int a=0;a<q;a++){
   inds[a].resize(G[a].size());
   H[a].reserve(G[a].size()*3);
   for(int s=0;s<(int)G[a].size();s++){
     auto& x=G[a][s];
     auto& pos=inds[a][s];pos.fill(-1);
     for(int r:{0,2,3}){
       if(n==2 && (r&1)!=w[a]-'0')continue;
       if(r==3 && !(x.front&1024))continue;
       pos[r]=H[a].size();
       Node y{};y.x=x.x|(n<=64?uint64_t(r)<<(n-2):0);y.front=(r<<9)|(x.front>>2);fill(y.to,y.to+8,-1);
       H[a].push_back(y);
     }
   }
 }
 for(int a=0;a<q;a++){
   int b=(a+1)%q;
   for(int s=0;s<(int)G[a].size();s++){
     auto& x=G[a][s];
     for(int r:{0,2,3}){
       int u=inds[a][s][r];if(u<0)continue;
       for(int c:allowed){
         if((c&1)&&!(r&2))continue;
         int t=x.to[r|((c&1)<<2)];if(t<0)continue;
         int g=out2[(c<<13)|(r<<11)|x.front];
         H[a][u].to[c]=inds[b][t][g];
       }
     }
   }
 }
 G.swap(H);
}
int prune(Stage& g){
 int q=g.size(),size=0;
 vector<int> start(q+1);
 for(int i=0;i<q;i++)start[i+1]=size+=g[i].size();
 if(size==0)return 0;
 vector<int> deg(size+1),order;vector<int> marked(size,0),phase(size);
 for(int a=0;a<q;a++)for(int i=0;i<g[a].size();i++){
   int u=start[a]+i;phase[u]=a;
   for(int c:allowed){
     int j=g[a][i].to[c]; if(j>=0)deg[start[(a+1)%q]+j]++;
   }
 }
 vector<int> revptr(size+1);partial_sum(deg.begin(),deg.end(),revptr.begin()+0);
 vector<int> rev(revptr.back());
 for(int a=0;a<q;a++)for(int i=0;i<g[a].size();i++){
   int u=start[a]+i;
   for(int c:allowed){
      int j=g[a][i].to[c];if(j>=0)rev[--revptr[start[(a+1)%q]+j]]=u;
   }
 }
 vector<int> stack;
 for(int x=0;x<size;x++)if(!marked[x]){
   stack.push_back(x);
   while(!stack.empty()){
      int u=stack.back();stack.pop_back();
      if(u<0){order.push_back(~u);continue;}
      if(marked[u])continue;
      marked[u]=1;stack.push_back(~u);
      int a=phase[u];
      for(int c:allowed){int j=g[a][u-start[a]].to[c];if(j>=0)stack.push_back(start[(a+1)%q]+j);}
   }
 }
 fill(marked.begin(),marked.end(),-1);
 vector<int> sizes;
 for(int i=size-1;i>=0;i--){
   int u=order[i];if(marked[u]!=-1)continue;
   int label=sizes.size();sizes.push_back(0);
   stack={u};while(!stack.empty()){
      int y=stack.back();stack.pop_back();
      if(marked[y]!=-1)continue;marked[y]=label;sizes[label]++;
      for(int j=revptr[y];j<revptr[y+1];j++)stack.push_back(rev[j]);
   }
 }
 vector<int> id(size,-1);int kept=0;
 for(int a=0;a<q;a++){
   int h=0;for(int x=start[a];x<start[a+1];x++)if(sizes[marked[x]]>1) id[x]=h++;
   kept+=h;
 }
 for(int a=0;a<q;a++){
   int h=0;for(int x=start[a];x<start[a+1];x++)if(id[x]>=0){
      Node y=g[a][x-start[a]];
      for(int c:allowed)if(y.to[c]>=0){
         int t=start[(a+1)%q]+y.to[c]; y.to[c]=(marked[t]==marked[x]?id[t]:-1);
      }
      g[a][h++]=y;
   }
   g[a].resize(h);
 }
 return kept;
}
// Only the first 48 cells next to the wall matter as labels. Higher bits are ignored.
// Under y=(10010)^infinity every infinite path is, after a finite prefix,
// internal to an SCC of size >1 (the phase advances modulo 5). The same holds
// after projection to each smaller width. Consequently SCC reduction is safe.
int main(){
 #ifdef NDEBUG
 #error Assertions must be enabled
 #endif
 const string w="10010";const int q=5;
 Node base{};base.front=0b10000000101;
 Stage g(q,{base});
 lookup();
 int kept=0;
 for(int n=2;n<=122;n+=2){grow(g,n,w);kept=prune(g);}
 assert(kept==167093);
 const U mask=(1ULL<<47)-1;
 map<U,set<U>> next;
 map<U,set<int>> labels;
 for(int a=0;a<q;a++)for(auto& x:g[a]){
   labels[x.x&mask].insert((x.x>>47)&1);
   for(int c:allowed)if(x.to[c]>=0)
     next[x.x&mask].insert(g[(a+1)%q][x.to[c]].x&mask);
 }
 assert(next.size()==15 && labels.size()==15);
 U special=0;int count=0;
 for(auto& [u,L]:labels)if(L.size()>1){count++;special=u;}
 assert(count==1 && special==0x0a8382a88808ULL);
 U p=special;
 for(int k=1;k<=15;k++){
   assert(next.at(p).size()==1);p=*next.at(p).begin();
   assert((k==15)==(p==special));
 }
 vector<int> mark,unmarked;
 int phase=-1;
 for(int j=0;j<q;j++)for(int k=0;k<(int)g[j].size();k++){
    U x=g[j][k].x;
    if((x&mask)==special){
        assert(phase==-1||phase==j);phase=j;
        ((x>>47&1)?mark:unmarked).push_back(k);
    }
 }
 assert(!mark.empty() && !unmarked.empty());
 cout<<"width 122 retained "<<kept<<", special W47 phase "<<phase<<" white "<<unmarked.size()<<" black "<<mark.size()<<endl;
 auto jump=[&](vector<int> S){
     for(int i=0;i<15;i++){
         int a=(phase+i)%q,b=(a+1)%q;
         vector<char> used(g[b].size());vector<int> T;
         for(int k:S)for(int c:allowed){
             int t=g[a][k].to[c];
             if(t>=0 && !used[t]){used[t]=1;T.push_back(t);}
         }
         S.swap(T);
     }
     for(int k:S)assert((g[phase][k].x&mask)==special);
     return S;
 };
 auto split=[&](vector<int> S){
    vector<int> B,W;
    for(int k:S)((g[phase][k].x>>47&1)?B:W).push_back(k);
    return make_pair(B,W);
 };
 auto white=unmarked;
 for(int k=1;k<=5;k++){
   white=split(jump(white)).second;
   cout<<"all-white block length "<<k+1<<": "<<white.size()<<" end states"<<endl;
 }
 assert(white.empty()); // excises an infinite white tail
 auto returns=[&](vector<int>S){
   map<int,vector<int>> endpoints;
   for(int j=1;j<=6 && !S.empty();j++){
      auto [B,W]=split(jump(S));
      if(!B.empty())endpoints[j]=move(B);
      S=move(W);
   }
   assert(S.empty());
   return endpoints;
 };
 set<int> lengths;
 set<pair<int,int>> pairs;
 for(auto& [r,S]:returns(mark)){
    lengths.insert(r);
    for(auto& [s,T]:returns(S))pairs.insert({r,s});
 }
 assert((lengths==set<int>{2,3,5}));
 assert((pairs==set<pair<int,int>>{{2,3},{2,5},{3,2},{5,2}}));
 cout<<"first-return pairs in units of 15 samples:";
 for(auto [r,s]:pairs)cout<<" "<<r<<","<<s;
 cout<<endl;
}
