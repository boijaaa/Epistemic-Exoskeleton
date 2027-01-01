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
 // The first phase is smallest. Track up to 64 different initial states in one pass.
 vector<vector<U>> F(q);
 vector<vector<int>> id(q);vector<vector<unsigned>> mask(q);
 for(int a=0;a<q;a++){
   int s=G[a].size(); F[a].resize(s);id[a].assign(s,-1);mask[a].resize(s);
 }
 int all=G[0].size();
 for(int lo=0;lo<all;lo+=64){
   for(auto& v:F) fill(v.begin(),v.end(),U(0));
   for(int p=lo;p<min(all,lo+64);p++)F[0][p]=U(1)<<(p-lo);
   for(int a=0;a<q-1;a++){
     for(int s=0;s<(int)G[a].size();s++){
       U reach=F[a][s]; if(!reach)continue;
       for(int c:allowed){
         int t=G[a][s].to[c];if(t>=0) F[a+1][t]|=reach;
       }
     }
   }
   for(int a=q-1;a>=0;a--){
     int b=(a+1)%q;
     for(int s=0;s<(int)G[a].size();s++){
       U reach=F[a][s];if(!reach)continue;
       U back=0;
       for(int c:allowed){
         int t=G[a][s].to[c];if(t<0)continue;
         U joint=F[b][t]&reach;
         if(joint){mask[a][s]|=1u<<c;back|=joint;}
       }
       F[a][s]=back;
     }
   }
 }
 int cnt=0;
 for(int a=0;a<q;a++){
   int j=0;
   for(int s=0;s<(int)G[a].size();s++)if(mask[a][s])id[a][s]=j++;
   cnt+=j;
 }
 if(!cnt)return 0;
 for(int a=0;a<q;a++){
   int b=(a+1)%q,j=0;
   for(int s=0;s<(int)G[a].size();s++)if(mask[a][s]){
     auto v=G[a][s];
     for(int c:allowed){
       if(mask[a][s]>>c&1){v.to[c]=id[b][v.to[c]];assert(v.to[c]>=0);}
       else v.to[c]=-1;
     }
     G[a][j++]=v;
   }
   G[a].resize(j);
 }
 // From width 4 on the symbolic word is not read again. Rotation preserves the cycle.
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
   if(peak>=cap)return {-n,peak};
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
