// Lift a putative periodic y-word to wider windows in steps of two cells.
// Site nearest the wall has bit 0. Each phase has its own state identifiers.
// 'front' holds 11 most inward bits, extended on the right by wall bits if needed.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Node{int front; int to[8];};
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
       Node y{};y.front=(r<<9)|(x.front>>2);fill(y.to,y.to+8,-1);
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
// Keep states on paths which can be continued arbitrarily far in both directions.
// The hidden state need not return when the output phase returns.
int trim(Stage& g){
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
string binary(const string&r){
 string w;
 for(auto c:r){
    w+="10";
    for(int j=0;j<c-'0';j++)w+="100";
 }
 return w;
}
pair<int,int> run(string const&r,int cap,int depth){
 string w=binary(r);
 Node base{}; base.front=0b10000000101;
 Stage g(w.size(),{base});
 int peak=0;
 for(int n=2;n<=depth;n+=2){
   grow(g,n,w);int count=trim(g);
   if(count==0)return {n,peak};
   peak=max(peak,count);
   if(peak>=cap)return {-n,peak};
 }
 return {-depth,peak};
}
void neck(vector<string>&lines,string s,int p,int n){
 // Primitive necklaces over 1..7 (lexicographically smallest rotation).
 int t=s.size();if(t==n){if(p==n)lines.push_back(s);return;}
 char c=t?s[t-p]:'1';
 if(t)neck(lines,s+c,p,n);else neck(lines,"1",1,n);
 for(char x=c+1;x<='7';x++)neck(lines,s+x,t+1,n);
}
int main(int argc,char**argv){
 if(argc<4)return 1;
 lookup();int cap=atoi(argv[1]),dep=atoi(argv[2]),n=atoi(argv[3]);
 vector<string> lines;string w;
 if(n)neck(lines,"",1,n);else while(cin>>w)lines.push_back(w);
 vector<pair<int,int>> results(lines.size());
 #pragma omp parallel for schedule(dynamic,8)
 for(int j=0;j<(int)lines.size();j++)results[j]=run(lines[j],cap,dep);
 for(int j=0;j<(int)lines.size();j++)cout<<lines[j]<<" "<<results[j].first<<" "<<results[j].second<<"\n";
 return 0;
}
