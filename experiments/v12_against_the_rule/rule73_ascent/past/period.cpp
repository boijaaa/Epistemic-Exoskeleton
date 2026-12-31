#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
uint64_t nodes,depth,lim;
vector<uint64_t>cnt;
string top;
int n;
void dfs(const string&y,int d);
void expand(const string&y,string&x,int i,int d){
 if(nodes>=lim)return;
 auto ok=[&](int j){
 char w=x[j];if(w!='0')return true;
 return y[j]=='1'+((x[(j+n-1)%n]=='0')^(x[(j+1)%n]=='0'));
 };
 if(i==n){
 if(ok(0)&&ok(n-1))dfs(x,d+1);
 return;
 }
 auto add=[&](char v){x[i]=v;if(i<2||ok(i-1))expand(y,x,i+1,d);};
 if(y[i]!='2')add(y[i]+1);
 if(y[i]!='0')add('0');
}
void dfs(const string&y,int d){
 if(nodes>=lim)return;
 if(d>depth){depth=d;top=y;}
 if(d>=cnt.size())cnt.push_back(0);
 cnt[d]++;
 nodes++;string x(n,'0');expand(y,x,0,d);
}
int main(int argc,char**argv){
 lim=stoull(argv[1]);int M=stoi(argv[2]);
 for(n=6;n<=M;n+=6)for(string w:{"001000"}){
  string s;for(int i=0;i<n;i+=6)s+=w;
  nodes=depth=0;top="";cnt.clear();
  dfs(s,0);cout<<n<<" "<<w<<" "<<nodes<<" "<<depth<<" "<<top<<" "<<(nodes==lim?"partial":"full")<<endl;
 }
}
