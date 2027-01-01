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
int prune(Stage& G){
 int q=G.size();
 int i=min_element(G.begin(),G.end(),[](auto&a,auto&b){return a.size()<b.size();})-G.begin();
 if(G[i].empty())return 0;
 rotate(G.begin(),G.begin()+i,G.end());
 // Drop a vertex which has no possible successor, or no possible predecessor.
 vector<vector<unsigned char>> ok(q);
 vector<vector<int>> ids(q);
 vector<vector<int>> useful(q);
 vector<vector<U>> F(q);
 vector<vector<unsigned char>> mask(q);
 for(int a=0;a<q;a++){
    int n=G[a].size();ok[a].resize(n,1);ids[a].resize(n,-1);F[a].resize(n);mask[a].resize(n);useful[a].reserve(n);
 }
 for(int rep=0;rep<2;rep++){
   for(int a=q-1;a>=0;a--){
      int b=(a+1)%q;
      for(int s=0;s<(int)G[a].size();s++)if(ok[a][s]){
        bool any=false;
        for(int c:allowed){
           int t=G[a][s].to[c]; if(t>=0&&ok[b][t])any=true;
        }
        if(!any)ok[a][s]=0;
      }
   }
   for(int a=0;a<q;a++){
      int b=(a+1)%q;
      for(int s=0;s<(int)G[a].size();s++)if(ok[a][s]){
        for(int c:allowed){
           int t=G[a][s].to[c]; if(t>=0&&ok[b][t])ok[b][t]=2;
        }
      }
      for(auto& x:ok[b])x=(x==2);
   }
 }
 vector<int> anchor;
 int best=INT_MAX;
 for(int a=0;a<q;a++){
    int n=count(ok[a].begin(),ok[a].end(),1);
    if(n<best){best=n;i=a;}
 }
 if(!best)return 0;
 rotate(G.begin(),G.begin()+i,G.end());rotate(ok.begin(),ok.begin()+i,ok.end());rotate(ids.begin(),ids.begin()+i,ids.end());rotate(F.begin(),F.begin()+i,F.end());rotate(mask.begin(),mask.begin()+i,mask.end());
 for(int x=0;x<(int)G[0].size();x++)if(ok[0][x])anchor.push_back(x);
 for(int lo=0;lo<best;lo+=64){
   for(auto& v:useful)v.clear();
   for(int p=lo;p<min(best,lo+64);p++){
      int s=anchor[p];F[0][s]=U(1)<<(p-lo);useful[0].push_back(s);
   }
   for(int a=0;a<q-1;a++){
     for(int s:useful[a]){
       U reach=F[a][s];
       for(int c:allowed){
         int t=G[a][s].to[c];if(t<0||!ok[a+1][t])continue;
         auto& v=F[a+1][t];
         if(!v)useful[a+1].push_back(t);
         v|=reach;
       }
     }
   }
   for(int a=q-1;a>=0;a--){
     int b=(a+1)%q;
     for(int s:useful[a]){
       U reach=F[a][s]; U back=0;
       for(int c:allowed){
         int t=G[a][s].to[c];if(t<0)continue;
         U joint=F[b][t]&reach;
         if(joint){mask[a][s]|=1u<<c;back|=joint;}
       }
       F[a][s]=back;
     }
     if(b!=0) for(int t:useful[b])F[b][t]=0;
   }
   for(int t:useful[0])F[0][t]=0;
 }
 int cnt=0;
 for(int a=0;a<q;a++){
   int j=0;
   for(int s=0;s<(int)G[a].size();s++)if(mask[a][s])ids[a][s]=j++;
   cnt+=j;
 }
 if(!cnt)return 0;
 for(int a=0;a<q;a++){
   int b=(a+1)%q,j=0;
   for(int s=0;s<(int)G[a].size();s++)if(mask[a][s]){
     auto v=G[a][s];
     for(int c:allowed){
       if(mask[a][s]>>c&1){v.to[c]=ids[b][v.to[c]];assert(v.to[c]>=0);}
       else v.to[c]=-1;
     }
     G[a][j++]=v;
   }
   G[a].resize(j);
 }
 return cnt;
}
pair<int,int> run(string const&w,int cap,int depth){
 Node base{}; base.front=0b10000000101;
 Stage g(w.size(),{base});
 int peak=0;
 for(int n=2;n<=depth;n+=2){
   grow(g,n,w);int count=prune(g);
   if(count==0)return {n,peak};
   peak=max(peak,count);
   if(n%10==0) {int small=1e9,large=0;for(auto& v:g){small=min(small,int(v.size()));large=max(large,int(v.size()));}cerr<<w.substr(0,22)<<" "<<n<<" "<<count<<" "<<small<<" "<<large<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;}if(peak>=cap)return {-n,peak};
 }
 return {-depth,peak};
}
int main(int argc,char**argv){
 if(argc<3)return 1;
 lookup();int cap=atoi(argv[1]),dep=atoi(argv[2]);
 vector<string> lines;string w;
 while(cin>>w){assert(w.size()>=3);lines.push_back(w);}
 vector<pair<int,int>> results(lines.size());
 #pragma omp parallel for schedule(dynamic,1)
 for(int j=0;j<(int)lines.size();j++){
   results[j]=run(lines[j],cap,dep);
   if(j%500==0){
    #pragma omp critical
    cerr<<j<<" of "<<lines.size()<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
   }
 }
 for(int j=0;j<(int)lines.size();j++)cout<<lines[j]<<" "<<results[j].first<<" "<<results[j].second<<"\n";
}
