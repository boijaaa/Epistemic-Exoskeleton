// Finite repetition bounds, adapted from dwell/pack/tails.cpp.
// g++ -O3 -std=c++17 finite_powers.cpp -o finite_powers && ./finite_powers
// Requires the Rule 73 wall and odd-site lemmas for sample m >= 4.
// Synthetic paths may be spurious. Every true path must project into each
// graph until all its vertices have been trimmed. No return of a hidden
// state after a single copy of the output word is imposed.
// Lift a putative periodic y-word to wider windows in steps of two cells.
// Site nearest the wall has bit 0. Each phase has its own state identifiers.
// 'front' holds 11 most inward bits, extended on the right by wall bits if needed.
#include <bits/stdc++.h>
using namespace std;
struct Node{int front; int to[8]; int left, right;};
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
       Node y{};y.left=x.left;y.right=x.right;y.front=(r<<9)|(x.front>>2);fill(y.to,y.to+8,-1);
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
// Each still-represented nonempty path has already lost at most
// its first node's left count at its left end and its last node's right count
// at the other end. B bounds any complete path lost so far.
// Extend both bounds by inheritance on lifting a vertex.
// Deleting a source vertex u transfers left[u]+1 to every successor.
// Deleting a sink vertex u transfers right[u]+1 to every predecessor.
int B;
int trim(Stage&g){
 int q=g.size();
 vector<vector<int>> id(q);
 int count=0;
 for(int i=0;i<q;i++){id[i].assign(g[i].size(),0); count+=id[i].size();}
 for(int a=0;a<q;a++)
   for(auto&x:g[a])for(int c:allowed)if(x.to[c]>=0)id[(a+1)%q][x.to[c]]++;
 for(;;){
   int before=count;
   for(int a=0;a<q;a++){
     int b=(a+1)%q;
     for(int i=0;i<(int)g[a].size();i++)if(id[a][i]==0){
       id[a][i]=-1;count--;auto &x=g[a][i];
       B=max(B,x.left+1+x.right);
       for(int c:allowed){int j=x.to[c];if(j>=0){auto&y=g[b][j];id[b][j]--;y.left=max(y.left,x.left+1);}}
     }
   }
   if(before==count||!count)break;
 }
 if(!count)return 0;
 for(;;){
   int before=count;
   for(int a=q-1;a>=0;a--){
     int b=(a+1)%q;
     for(int i=0;i<(int)g[a].size();i++)if(id[a][i]>0){
       auto&x=g[a][i];bool survives=false;
       for(int c:allowed){int j=x.to[c];if(j>=0){
         if(id[b][j]>0)survives=true;
         else {assert(id[b][j]==-2); x.right=max(x.right,g[b][j].right+1);}
       }}
       if(!survives){id[a][i]=-2;count--;B=max(B,x.left+1+x.right);}
     }
   }
   if(before==count||!count)break;
 }
 if(!count)return 0;
 for(auto&v:id){int m=0;for(int&k:v)k=k>0?m++:-1;}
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

string encode(string t) {
 t.erase(remove(t.begin(),t.end(),' '),t.end());
 assert(t.size()%3==0);
 for(int i=1;i<(int)t.size();i+=3) --t[i];
 for(char c:t)assert(c>='1' && c<='7');
 return binary(t);
}
void check(string name, string V, string first, string second,
           int depth, int bound, int shared) {
 string W=encode(V+" "+first);
 Node base{}; base.front=0b10000000101;
 Stage g(W.size(),{base});
 B=0; bool exhausted=false;
 for(int n=2;n<=depth;n+=2){
   grow(g,n,W);
   int count=trim(g);
   if(count==0){
     exhausted=true; assert(n==depth && B==bound);
     cout<<name<<" width="<<n<<" period_samples="<<W.size()
         <<" upper_bound="<<B<<"\n";
     break;
   }
 }
 if(!exhausted || B!=bound) throw runtime_error("check failed");
 // If the two equal shared-round histories start 11 rounds apart,
 // the first shared+1 rounds are a suffix of copies of W.
 // They are followed by V then the other branch.
 string t=V+" "+first, history="";
 vector<string> rounds;
 istringstream in(t);
 for(string word;in>>word;) rounds.push_back(word);
 assert(rounds.size()==11);
 for(int k=0;k<=shared;++k) history=rounds[10-k%11]+history;
 string h=encode(history), alt=encode(V+" "+second)+"101";
 int common=0;
 while(common<(int)alt.size() && alt[common]==W[common%W.size()])++common;
 assert(common<(int)alt.size());
 // Up to four initial samples may be outside the scope of the wall lemma.
 assert((int)h.size()+common-4>B);
 cout<<name<<" lag=11 impossible_from="<<shared
     <<" forced_samples="<<h.size()+common
     <<" even_after_discarding_four="<<h.size()+common-4<<"\n";
}
int main(){
 lookup();
 check("V1", "121 121 473 341 121 122 122 122 121 321", "222", "631", 102, 912, 33);
 check("V3", "121 321 121 221 221 321 121 221 221 221", "353", "221", 56, 365, 10);
}
