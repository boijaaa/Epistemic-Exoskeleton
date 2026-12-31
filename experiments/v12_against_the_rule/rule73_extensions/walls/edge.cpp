// Exact wall-return filter. g++ -O3 -std=c++17 edge.cpp -o edge
#include <bits/stdc++.h>
using namespace std;
using U = uint64_t;
struct Vertex {
  unsigned prefix;
  int dst[8];
  Vertex(unsigned p = 0):prefix(p){fill(dst,dst+8,-1);}
};
using Graph=vector<Vertex>;
const int WALL=0x7501;
int next_pair(unsigned v) {
  for(int j=0;j<7;j++){
    unsigned a=v,b=v>>1,c=v>>2;
    v=~(a|b|c)|(b&(a^c));
  }
  return v&3;
}
// Low bit is leftmost. Rightmost w-2 output cells follow the old
// transition indexed by the preceding three cells. Compute two new ones.
Graph lift(const Graph& a) {
  int n=a.size();
  vector<array<int,4>> id(n);
  Graph b;b.reserve(n*3);
  for(int i=0;i<n;i++){
    id[i].fill(-1);
    for(unsigned x:{0u,1u,3u}){
      if(x==3 && !(a[i].prefix&1))continue;
      id[i][x]=b.size();
      b.emplace_back(((a[i].prefix<<2)|x)&65535);
    }
  }
  for(int i=0;i<n;i++)for(int x:{0,1,3})if(id[i][x]>=0){
    auto &u=b[id[i][x]];
    for(int q:{0,2,3,6,7}){
      if(q>=6 && !(x&1))continue;
      int j=a[i].dst[(q>>2)|(x<<1)];
      if(j<0)continue;
      int y=next_pair((u.prefix<<3)|q);
      u.dst[q]=id[j][y];
    }
  }
  return b;
}
using Adj=vector<vector<int>>;
struct Search {
  int n,lim;
  Adj g;
  vector<U> mask;
  vector<vector<int>> layers;
  vector<int> touched;
  Search(int n,int l):n(n),lim(l),g(n),mask(n),layers(l+1){}
  void bfs(int x){
    layers[0].push_back(x);mask[x]=1;touched.push_back(x);
    for(int d=1;d<=lim;d++){
      auto &dst=layers[d];U bit=U(1)<<d;
      for(int i:layers[d-1])for(int j:g[i])if(j>=x&&!(mask[j]&bit)){
        if(!mask[j])touched.push_back(j);
        mask[j]|=bit;dst.push_back(j);
      }
      if(dst.empty())break;
    }
  }
  void clear(){
    for(int i:touched)mask[i]=0;
    touched.clear();for(auto&z:layers)z.clear();
  }
};
void filter(Graph& a,int k,bool exact){
  int n=a.size();Adj G(n),R(n);
  vector<int> out(n),in(n),queue;
  vector<bool> active(n,true);
  for(int i=0;i<n;i++)for(int j:a[i].dst)if(j>=0){
    if(find(G[i].begin(),G[i].end(),j)==G[i].end()){
      G[i].push_back(j);R[j].push_back(i);
    }
  }
  for(int i=0;i<n;i++){
    out[i]=G[i].size();in[i]=R[i].size();
    if(!out[i]||!in[i]){active[i]=false;queue.push_back(i);}
  }
  while(!queue.empty()){
    int x=queue.back();queue.pop_back();
    for(int v:G[x])if(active[v]&&--in[v]==0){active[v]=false;queue.push_back(v);}
    for(int v:R[x])if(active[v]&&--out[v]==0){active[v]=false;queue.push_back(v);}
  }
  vector<int> perm;
  for(int i=0;i<n;i++)if(active[i])perm.push_back(i);
  int m=perm.size();
  if(exact&&m>0){
    vector<double> from(n,1),to(n,1),tmp(n);
    for(int k0=0;k0<9;k0++){
      for(int i:perm){tmp[i]=0;for(int j:G[i])if(active[j])tmp[i]+=to[j];}
      to.swap(tmp);
      for(int i:perm){tmp[i]=0;for(int j:R[i])if(active[j])tmp[i]+=from[j];}
      from.swap(tmp);
    }
    sort(perm.begin(),perm.end(),[&](int i,int j){return from[i]*to[i]>from[j]*to[j];});
  }
  vector<int> rank(n,-1);
  for(int i=0;i<m;i++)rank[perm[i]]=i;
  if(exact&&m>0){
    int h=k/2,hh=k-h;
    Search f(m,h),r(m,hh);
    vector<unsigned char> ok(m,0);
    for(int i=0;i<m;i++)for(int j:G[perm[i]])if(rank[j]>=0){
      f.g[i].push_back(rank[j]);r.g[rank[j]].push_back(i);
    }
    vector<int> joint,front,tail,seen(m,0);int iter=0;
    auto mark=[&](int u,int v){
      auto& g=f.g[u];
      ok[u]|=1u<<(find(g.begin(),g.end(),v)-g.begin());
    };
    auto trace=[&](Search& s,Search& rev,bool back){
      front=joint;
      for(int d=s.lim;d>=1;--d){
        ++iter;tail.clear();
        for(int v:front)for(int u:rev.g[v])if((s.mask[u]>>(d-1))&1){
          if(back)mark(v,u);else mark(u,v);
          if(seen[u]!=iter){seen[u]=iter;tail.push_back(u);}
        }
        front.swap(tail);
      }
    };
    for(int x=0;x<m;x++){
      f.bfs(x);
      if(!f.layers[h].empty()){
        r.bfs(x);
        joint.clear();
        for(int v:r.layers[hh])if((f.mask[v]>>h)&1)joint.push_back(v);
        if(!joint.empty()){trace(f,r,false);trace(r,f,true);}
        r.clear();
      }
      f.clear();
    }
    for(int i=0;i<m;i++){
      int t=perm[i];active[t]=(ok[i]!=0);
      if(active[t])for(int& j:a[t].dst)if(j>=0&&rank[j]>=0){
        auto &g=f.g[i];int z=find(g.begin(),g.end(),rank[j])-g.begin();
        if(!(ok[i]>>z&1))j=-1;
      }
    }
  }
  int pos=0;
  for(int i=0;i<n;i++)rank[i]=(active[i]?pos++:-1);
  for(int i=0;i<n;i++)if(active[i]){
    Vertex v=a[i];for(int &j:v.dst)if(j>=0)j=rank[j];
    a[rank[i]]=v;
  }
  a.resize(pos);
}
int main(int argc,char**argv){
 if(argc<2)return 1;
 int k=atoi(argv[1]),limit=argc>2?atoi(argv[2]):100000;
 if(k<2||k>126)return 1;
 Graph g(1,Vertex(WALL));fill(g[0].dst,g[0].dst+8,0);
 printf("moves,width,vertices,labels,elapsed\n");
 for(int w=2;w<=limit;w+=2){
   g=lift(g);bool ex=w>=22&&(w%6==0||g.size()<18000);
   filter(g,k,ex);
   size_t labels=0;for(auto&x:g)for(int j:x.dst)labels+=j>=0;
   printf("%d,%d,%zu,%zu,%.3f\n",k,w,g.size(),labels,double(clock())/CLOCKS_PER_SEC);
   fflush(stdout);if(g.empty())return 0;
   if(g.size()>4000000)return 3;
 }
 return 2;
}
