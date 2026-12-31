#include<bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Keep assertions enabled
#endif
// bit 0 at B, bit 1 at A, bit 2 at D, bit 3 at C.
// f stores zero waits (firing), w stores two-step waits.
struct State {
 uint64_t f,w;int j;
 State(uint64_t a,uint64_t b,int c):f(a),w(b),j(c){}
 State add(int i,int x){return {f|uint64_t(x==0)<<i,w|uint64_t(x==2)<<i,j};}
 State step(int ext){return {~(f|w),f&((f<<1|ext)^(f>>1)),j};}
 State crop(int n){uint64_t m=(uint64_t(1)<<n)-1;return {f&m,w&m,j};}
 int val(int i){return (f>>i&1)?0:(w>>i&1)?2:1;}
};
void audit(int number, string word, int r, int h) {
 // A shift by one pair changes the scheduled firing phase by +1 or -1.
 string pat;
 assert(word.size()%2==0);
 for(int i=0;i<word.size();i+=2){
   assert(word[i]==word[i+1]);
   int a=(word[(i+2)%word.size()]-word[i]+3)%3;
   assert(a);
   pat+=a==1?'+':'-';
 }
 const int N=17,m=pat.size();
 vector<State>T;
 vector<pair<int,int>> E;
 for(int i=0;i<m;i++){
  T.emplace_back(15,0,i);
  if(pat[i]=='+'){
   T.emplace_back(15,0,i+m);
   for(int d=1;d<=2;d++)for(int c=0;c<=2;c++)T.push_back(State(3,0,i+m).add(2,d).add(3,c));
  }
 }
 for(int i=0;i<T.size();i++)for(int j=0;j<T.size();j++)E.emplace_back(i,j);
 for(int n=5;n<=N;n++){
  vector<State>V;
  vector<pair<int,int>> F;
  for(auto a:T)for(int x=0;x<3;x++)V.push_back(a.add(n-1,x));
  // Extend both endpoint words by one trit. Test all extra left inputs.
  for(auto [i,j]:E)for(int v=3*i;v<3*i+3;v++){
    auto b=V[v];int p=b.j;
    bool first=p<m&&pat[p]=='+';
    bool stall=p>=m&&!(b.f&4);
    int next=first?m+p:stall?p:(p+1)%m;
    if(T[j].j!=next)continue;
    int g=first?27:stall?9:3;
    int step=stall?3:5;
    int bits=0;
    for(int k=0;k<g;k++){
     State a=b;
     for(int q=k,u=n;u<n+3;u++,q/=3)a=a.add(u,q%3);
     for(int z=0;z<step;z++)a=a.step(z%3==(first?1:2));
     if((a.f&3)!=3)abort();
     if(!first&&!stall)a=State(a.f<<2|3,a.w<<2,a.j);
     auto c=a.crop(n-1);
     if(c.f==T[j].f && c.w==T[j].w)bits|=1<<a.val(n-1);
    }
    for(int x=0;x<3;x++)if(bits>>x&1)F.emplace_back(v,j*3+x);
  }
  // Keep only strong components where a pair is reached.
  int K=V.size();
  vector<int>order(K),comp(K,-1),low(K),st,id(K,-1),can(K),head(K+1),dest(F.size());
  for(auto [i,j]:F)head[i+1]++;
  for(int i=1;i<=K;i++)head[i]+=head[i-1];
  for(auto [i,j]:F)dest[--head[i+1]]=j;
  for(int i=0;i<K;i++)head[i]=head[i+1];head[K]=F.size();
  int nr=0;
  auto dfs=[&](auto&f,int i)->void{
   low[i]=order[i]=++nr;st.push_back(i);
   for(int k=head[i];k<head[i+1];k++){
    int j=dest[k];if(!order[j])f(f,j);
    if(comp[j]==-1)low[i]=min(low[i],low[j]);
   }
   if(low[i]==order[i]){int x;do{x=st.back();st.pop_back();comp[x]=i;}while(x!=i);}
  };
  for(int i=0;i<K;i++)if(!order[i])dfs(dfs,i);
  for(auto [i,j]:F)if(comp[i]==comp[j]&&V[i].j<m)can[comp[i]]=1;
  E.clear();T.clear();
  vector<int>count(m*2);
  for(int i=0;i<K;i++)if(can[comp[i]]){id[i]=T.size();T.push_back(V[i]);count[V[i].j]++;}
  for(auto [i,j]:F)if(comp[i]==comp[j]&&id[i]>=0)E.emplace_back(id[i],id[j]);
  assert(!T.empty());
 }
 // A certificate on the final graph: d[j] <= d[i] + cost(i).
 // Therefore the sum of costs is nonnegative around every cycle.
 using I=long long;
 vector<I>dist(T.size());
 auto cost=[&](int i)->I{return T[i].j<m ? -r : (T[i].f&4)?0:h*m;};
 for(int round=0;round<500;round++){
  bool change=false;
  for(auto [i,j]:E){
   I x=dist[i]+cost(i);
   if(dist[j]>x){dist[j]=x;change=true;}
  }
  if(!change)break;
 }
 for(auto [i,j]:E)assert(dist[j]<=dist[i]+cost(i));
 int pos=count(pat.begin(),pat.end(),'+');
 int num=2*m*h,den=5*(m+pos)*h+3*r,g=gcd(num,den);
 cout<<number<<","<<word<<","<<pat<<","<<T.size()<<","<<E.size()<<","
     <<r<<"/"<<h<<","<<num/g<<"/"<<den/g<<endl;
}
int main(){
 cout<<"id,waits,signs,vertices,edges,K_per_repeat_lower,speed_upper"<<endl;
 audit(3,  "0011",1,1);
 audit(28, "0011001122",26,5);
 audit(33, "001100110022",3,1);
 audit(60, "00110011001122",6,1);
 audit(62, "00110011220022",3,1);
 audit(68, "0011001100221122",6,1);
 audit(90, "0011001100220022",3,1);
 audit(122,"0011001122001122",9,2);
}
