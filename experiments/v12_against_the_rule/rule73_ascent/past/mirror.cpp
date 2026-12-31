#include <iostream>
#include <string>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
uint64_t nodes,depth,lim;
string top;
int n;
void dfs(const string&y,int d);
void expand(const string&y,string&x,int i,int d){
 if(nodes>=lim)return;
 if(i==n+1){dfs(x,d+1);return;}
 auto add=[&](char v){
   if(i>1&&x[i-1]=='0'&&y[i-1]!='1'+((x[i-2]=='0')^(v=='0')))return;
   x[i]=v;expand(y,x,i+1,d);
 };
 if(y[i]!='2')add(y[i]+1);
 if(y[i]!='0')add('0');
}
void dfs(const string&y,int d){
 if(nodes>=lim)return;
 if(d>depth){depth=d;top=y;}
 if(nodes++>=lim||y[n]=='2')return;
 string x(n+1,'0');x[0]='0'+(1-d%2);expand(y,x,1,d);
}
int main(int argc,char**argv){
 lim=stoull(argv[1]);int M=stoi(argv[2]);
 for(n=6;n<=M;n+=6)for(string w:{"001000","211120"}){
  string s="0";for(int i=0;i<n;i+=6)s+=w;
  nodes=depth=0;top=s;
  dfs(s,0);
  cout<<n<<" "<<w<<" "<<nodes<<" "<<depth<<" "<<top<<" "<<(nodes==lim?"partial":"full")<<endl;
 }
}
