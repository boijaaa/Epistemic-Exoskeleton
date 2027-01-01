#include <bits/stdc++.h>
using namespace std;
int code(int n,int x){
 int p=1,y=0;
 int c=x%3;x/=3;int b=x%3;x/=3;
 for(int i=2;i<n;i++){
    int a=x%3;x/=3;
    y+=p*(b==2?0:(b+((a==b)^(b==c))));
    c=b;b=a;p*=3;
 }
 return y;
}
const string lab[3][3]={{"","110012","110010"},{"121001","","120010"},{"101001","101002",""}};
using V=vector<int>;
int main(int argc,char**argv){
 int d=argc>1?atoi(argv[1]):6;
 int N=1;for(int i=0;i<2*d;i++)N*=3;
 V now={0,1,2};
 for(int j=1;j<=d;j++){
    V next(now.size()*9);
    for(int x=0;x<(int)next.size();x++)next[x]=now[code(2*j+1,x)];
    now.swap(next);
 }
 vector<int> mark(N);int step=0;
 auto advance=[&](V cur,string word){
   for(char c:word){
     ++step;V nxt;
     for(int x:cur)for(int y=3*x;y<3*x+3;y++)if(now[y]==c-'0'&&mark[y%N]!=step){
          mark[y%N]=step;nxt.push_back(y%N);
     }
     cur.swap(nxt);
   }
   sort(cur.begin(),cur.end());return cur;
 };
 V start(N);iota(start.begin(),start.end(),0);
 using Key=tuple<int,int,V>;
 set<Key> seen;
 deque<pair<Key,string>> q;
 for(int x=0;x<3;x++)q.push_back({Key{x,x==1?0:-1,start},to_string(x)});
 int extra=0,stops=0;
 while(!q.empty()){
    auto [obj,p]=move(q.front());q.pop_front();
    auto &[a,r,u]=obj;
    for(int b=0;b<3;b++)if(a!=b){
       V v=advance(u,lab[a][b]);bool bad=(b==1&&r==0);
       if(bad){assert(v.empty());stops++;continue;}
       if(v.empty()){
           if(extra<10)cout<<"excluded "<<p<<b<<endl;
           extra++;continue;
       }
       Key k{b,b==1?0:(r<0?-1:1-r),move(v)};
       if(seen.insert(k).second)q.push_back({move(k),p+to_string(b)});
    }
 }
 cout<<"depth "<<d*2<<" states "<<3+seen.size()<<" stops "<<stops<<" extra "<<extra<<endl;
}
