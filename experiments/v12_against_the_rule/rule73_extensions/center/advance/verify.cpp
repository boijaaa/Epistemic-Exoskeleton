#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions are required
#endif
constexpr int INF=10000000;
constexpr int K=17;
// Edge label r: the outer neighbor of the last clock must fire (1),
// stay silent (0), or is unconstrained (2). bits are in spatial order,
// lowest bit corresponding to that last clock.
struct Edge{int a,b,r;};
struct Node{int phase;uint64_t bits;};
struct Strip{
 int q;
 vector<Node> v;
 vector<Edge> g;
 Strip(string l,string x):q(l.size()){
   for(int t=0;t<q;t++){
    v.push_back({t,uint64_t(2*(l[t]-'0')+(x[t]-'0'))});
    g.push_back({t,(t+1)%q,x[t]=='1'?int((l[t]-'0')^(x[(t+2)%q]=='0')):2});
   }
 }
 void extend(){
  vector<Node> u;
  vector<Edge> f;
  for(auto a:v)for(int w=0;w<3;w++)u.push_back({a.phase,2*a.bits+int(w==0)});
  for(auto e:g){
   int a=e.a*3,b=e.b*3;
   if(e.r!=1){ f.push_back({a+1,b,2}); f.push_back({a+2,b+1,2}); }
   if(e.r!=0){ f.push_back({a,b+1,int(v[e.a].bits&1)}); f.push_back({a,b+2,1-int(v[e.a].bits&1)}); }
  }
  // Remove sinks to exhaustion. Keep all sources and their transient paths.
  vector<int> deg(u.size()),indeg(u.size()+1),key(u.size(),-1);
  for(auto e:f)deg[e.a]++,indeg[e.b+1]++;
  partial_sum(indeg.begin(),indeg.end(),indeg.begin());
  vector<int>B(f.size()),idx=indeg,Q;
  for(auto e:f)B[idx[e.b]++]=e.a;
  for(int i=0;i<deg.size();i++)if(!deg[i])Q.push_back(i);
  for(int j=0;j<Q.size();j++){
   int a=Q[j];for(int k=indeg[a];k<indeg[a+1];k++)if(!--deg[B[k]])Q.push_back(B[k]);
  }
  v.clear();g.clear();
  for(int i=0;i<deg.size();i++)if(deg[i]){key[i]=v.size();v.push_back(u[i]);}
  for(auto e:f)if(deg[e.a]&&deg[e.b]){g.push_back({key[e.a],key[e.b],e.r});}
 }
 void process(int i,int k,int lead, vector<string>&S,vector<vector<vector<int>>>&cost){
   int W=S.size();
   vector<uint64_t> bad(v.size());
   vector<uint64_t> goal(q);
   for(int t=0;t<q;t++)for(int j=0;j<k+2;j++)goal[t]=goal[t]*2+(S[(i+j<W)?i+j:lead+((i+j-W)%(W-lead))][t]-'0');
   for(int a=0;a<v.size();a++){
    uint64_t f=v[a].bits^goal[v[a].phase];bad[a]=((f|(f>>1))&((1ULL<<k)-1));
   }
   // Compute max allowed time-node histories by reverse longest path.
   vector<int> deg(v.size()),len(v.size()),queue;
   for(auto e:g)deg[e.b]++;
   for(int a=0;a<v.size();a++)if(!deg[a])queue.push_back(a);
   vector<int>start(v.size()+1),id(g.size());
   for(auto e:g)start[e.a+1]++;
   partial_sum(start.begin(),start.end(),start.begin());vector<int>nxt=start;
   for(auto e:g)id[nxt[e.a]++]=e.b;
   for(size_t jj=0;jj<queue.size();jj++){
     int a=queue[jj];
     for(int e=start[a];e<start[a+1];e++){
       int b=id[e];len[b]=max(len[b],len[a]+1);
       if(!--deg[b])queue.push_back(b);
     }
   }
   vector<vector<int>> miss(q,vector<int>(k+1,-1));
   for(int a=0;a<v.size();a++){
    int t=v[a].phase;
    uint64_t f=bad[a];while(f){
      int j=__builtin_ctzll(f);f&=f-1;
      miss[t][k-j]=max(miss[t][k-j],deg[a]?INF:len[a]);
    }
   }
   for(int s=0;s<q;s++)for(int j=1;j<=k;j++){
     int delay=0;
     for(int t=0;t<q;t++){
       int D=miss[t][j];
       if(D==INF){delay=INF;break;}
       if(D>=0)delay=max(delay,D-(D+s-t+q)%q+1);
     }
     cost[i][s][j]=delay;
   }
 }
};
// Check a finite, explicit certificate for each input word.
int main(int argc,char**argv) {
 assert(argc==3);
 ifstream words(argv[1]),cert(argv[2]);
 assert(words&&cert);
 int w,lead,caseid=0;
 cout<<"id,q,i0,s0,H,D,slack,max_delay1,max_states,offsets_failed\n";
 while(words>>w>>lead) {
  assert(0<=lead && lead<w && w>=2);
  vector<string>S(w);
  for(auto&z:S)words>>z;
  int q=S[0].size(),mx=0,h=w-lead;
  assert(q>0 && q%2==0);
  auto at=[&](int i)->int{return i<w?i:lead+(i-lead)%h;};
  auto bit=[&](int i,int t)->int{return S[at(i)][t%q]-'0';};
  for(auto&z:S)assert(z.size()==q && z.find_first_not_of("01")==string::npos);
  for(int t=0;t<q;t++)assert(bit(0,t)==t%2);
  for(int i=1;i<=w;i++)for(int t=0;t<q;t++) {
   assert(bit(i,t)||bit(i,t+1)||bit(i,t+2));
   if(bit(i,t)){
    int gap=2+(bit(i-1,t)^bit(i+1,t));
    for(int u=1;u<gap;u++)assert(!bit(i,t+u));
    assert(bit(i,t+gap));
   }
  }
  vector<vector<vector<int>>> cost(w,vector<vector<int>>(q,vector<int>(K+1,INF)));
  int bound=0;
  for(int i=0;i<w;i++){
   Strip g(S[i],S[at(i+1)]);
   for(int k=1;k<=K;k++){
    g.extend();
    assert(!g.v.empty() && g.v.size()<INF);
    mx=max(mx,int(g.v.size()));
   }
   g.process(i,K,lead,S,cost);
   for(int t=0;t<q;t++)bound=max(bound,cost[i][t][1]);
  }
  assert(bound<INF);
  int i0,s0,count;
  cert>>i0>>s0>>count;
  assert(cert && lead<=i0 && i0<w && 0<=s0 && s0<q && count>0);
  int H=0,D=0;
  for(int u=0;u<count;u++){
   int j,d;
   cert>>j>>d;
   assert(cert && 1<=j && j<=K && d>=0 && d<INF);
   assert(cost[at(i0+H)][(s0+D)%q][j]<=d);
   H+=j;
   D+=d;
  }
  string comment;
  getline(cert,comment);
  assert(H%h==0 && D%q==0 && 2*D<7*H);
  // For each phase of the first clock, contradict the known wall triple.
  for(int off=0;off<q;off+=2){
   bool fail=false;
   for(int m=w+4;m<w+4+lcm(h,q);m++)
    for(int r=0;r<3;r++)
     if(bit(2*m-2+r,7*m+3+off)!=(r>0))fail=true;
   assert(fail);
  }
  cout<<++caseid<<','<<q<<','<<i0<<','<<s0<<','<<H<<','<<D<<','<<7*H-2*D
      <<','<<bound<<','<<mx<<','<<q/2<<endl;
 }
 assert(caseid==9);
}
