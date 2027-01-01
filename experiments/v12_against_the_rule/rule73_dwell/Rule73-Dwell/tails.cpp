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
 int q=g.size();
 vector<vector<int>> id(q);
 int count=0;
 for(int i=0;i<q;i++){id[i].assign(g[i].size(),1); count+=id[i].size();}
 for(;;){
   int before=count;
   for(int a=0;a<q;a++){
     int b=(a+1)%q;
     for(int i=0;i<(int)g[a].size();i++)if(id[a][i]){
       for(int c:allowed){int j=g[a][i].to[c];if(j>=0&&id[b][j])id[b][j]=2;}
     }
     int alive=0;
     for(int& k:id[b]){if(k==1)count--; k=(k==2);alive+=k;}
     if(!alive)return 0;
   }
   for(int a=q-1;a>=0;a--){
     int b=(a+1)%q;
     int alive=0;
     for(int i=0;i<(int)g[a].size();i++)if(id[a][i]){
       int ok=0;
       for(int c:allowed){int j=g[a][i].to[c];if(j>=0&&id[b][j]){ok=1;break;}}
       if(!ok){id[a][i]=0;count--;}
       alive+=ok;
     }
     if(!alive)return 0;
   }
   if(before==count)break;
 }
 for(auto&v:id){int m=0;for(int&k:v)k=k?m++:-1;}
 for(int a=0;a<q;a++){
   int b=(a+1)%q,j=0;
   for(int i=0;i<(int)g[a].size();i++)if(id[a][i]>=0){
     Node x=g[a][i];
     for(int c:allowed)if(x.to[c]>=0)x.to[c]=id[b][x.to[c]];
     g[a][j++]=x;
   }
   g[a].resize(j);
 }
 return count;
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
