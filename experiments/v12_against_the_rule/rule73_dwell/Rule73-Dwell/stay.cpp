#include <cstdint>
#include <ctime>
// Rule 73, moving wall. Low bit = observed y. Uses the fixed wall and
// odd black neighbor constraints from wall73.lean. A larger graph can admit
// spurious paths, but absence of any path excludes actual occurrence.
// r=d_1 ... d_n is equivalent to 10 (100)^d1 10 ... (100)^dn 101.
#include <array>
#include <vector>
#include <string>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <unordered_map>
using namespace std;
using U=uint64_t;
struct Node{
    array<int,6> to;
    int n=0;
    void add(int j){for(int i=0;i<n;i++)if(j==to[i])return;assert(n<6);to[n++]=j;}
};
struct Graph{
 vector<U> S;
 vector<Node> G;
 vector<int> last;
 int id=0;
 int depth;
 Graph(int n):depth(n){
    assert(n<=50&&n>=10&&n%2==0);
    unordered_map<U,int> ids;
    auto add=[&](U s)->int{
        auto t=ids.emplace(s,S.size());
        if(t.second){S.push_back(s);G.emplace_back();}
        return t.first->second;
    };
    string a(300,'0');a[150]='1';
    int old=-1;
    for(int t=0;t<=31;t++){
       if(t%7==3){
           int at=150-t+4*(t/7)-4;
           U z=0; for(int j=at-n;j<at;j++)z=z*2+a[j]-'0';
           int k=add(z);
           if(old>=0)G[old].add(k);
           old=k;
       }
       string b; for(int i=0;i<(int)a.size()-2;i++){
           int v=4*(a[i]-48)+2*(a[i+1]-48)+(a[i+2]-48);
           b+=char(48+((73>>v)&1));
       } a=b;
    }
    // The graph starts with all four observed initial edges. Extra
    // edges from the early vertices enlarge the overapproximation.
    for(size_t i=0;i<S.size();i++){
        U z=S[i];
        for(U c:{0,2,3,6,7}){
            if((c&1)&&!(z>>(n-1)))continue;
            U u=((c<<n)|z)<<11|0b10000000101;
            for(int t=0;t<7;t++)u=~(u|u>>1|u>>2)|(u>>1&(u^u>>2));
            int j=add(u&((U(1)<<n)-1));G[i].add(j);
        }
    }
    last.resize(G.size(),-1);
 }
 vector<int> step(vector<int> const& v,int bit){
    vector<int> a;a.reserve(v.size());id++;
    for(int i:v)if((S[i]&1)==U(bit)){
        for(int j=0;j<G[i].n;j++){
            int t=G[i].to[j];if(last[t]!=id){last[t]=id;a.push_back(t);}
        }
    }
    return a;
 }
 void dfs(vector<int> a,string p,int len){
    for(int i=1;i<=7;i++){
       a=step(step(step(a,1),0),0);
       auto b=step(step(a,1),0);
       if(b.empty())continue;
       string k=p+char(48+i);
       if(step(b,1).empty())continue;
       cout<<k<<"\n";
       if(int(k.size())<len)dfs(b,k,len);
    }
 }
 void run(int len){
    vector<int> start;
    for(int i=0;i<(int)G.size();i++)start.push_back(i);
    cerr<<"width "<<depth<<" states "<<S.size()<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
    auto a=step(step(start,1),0);
    dfs(a,"",len);
    for(string s:{"12345","12347","1234567","7654321","124567"}){
        auto b=a;
        for(char c:s){
            for(int j=0;j<c-'0';j++)b=step(step(step(b,1),0),0);
            b=step(step(b,1),0);
        }
        if(!step(b,1).empty())cout<<s<<"\n";
    }
    cerr<<"finished width "<<depth<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
};
int main(int argc,char**argv){assert(argc==3);Graph(atoi(argv[1])).run(atoi(argv[2]));}
