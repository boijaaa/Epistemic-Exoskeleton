#include "core12.h"
int id=0;
vector<Row> variants[6]; long long cnt[8]={};
set<Multi<6>> sixes;
void rec(int d){
 if(d==6){
   Multi<6>H;copy_n(P.begin(),6,H.begin());H=canonize(H);
   if(!sixes.insert(H).second)return;
   cout<<"#"<<sixes.size()<<endl;
   for(auto r:H)cout<<sr(r)<<endl;
   cout<<endl;return;
 }
 int idx=0;
 for(auto &r:variants[d]){
   if(!d && idx++%2)continue;
   bool ok=true;
   for(int i=0;i<d;i++)if(!connected(P[i],r)){ok=false;break;}
   if(!ok)continue;
   P[d]=r;
   if(d>1&&!t.unique(P,d+1))continue;
   cnt[d+1]++;
   rec(d+1);
 }
}
int main(int argc,char**argv){
  int stride=argc>1?stoi(argv[1]):1,start=argc>2?stoi(argv[2]):0;
  string s;
  while(getline(cin,s)){
   id++;
   for(int i=0;i<6;i++){
      getline(cin,s);string t;stringstream q(s);
      Row r={};int m=0;while(q>>t){for(char c:t)r[m]|=1<<(c-48);m++;}
      if(m!=5||accumulate(r.begin(),r.end(),0)!=1023)throw 1;
      variants[i].clear();
      for(int j=0;j<5;j++){
         M g=r[j];for(int a=g;;a=(a-1)&g){
            if(a>(a^g))for(int s:{a,a^g}){
              Row q=r;
              q[j]=1024|s; q[5]=2048|(g^s);
              if(!(q[0]&1))swap(q[0],q[5]);
              variants[i].push_back(q);
            }
            if(!a)break;
         }
      }
   }
   getline(cin,s);
   if((id-1)%stride!=start)continue;
   sort(variants,variants+6,[](auto &a,auto&b){return a.size()<b.size();});
   rec(0);
   if((id-1)%(50*stride)==start){
     cerr<<id<<" ";for(auto c:cnt)cerr<<c<<" ";cerr<<" new "<<sixes.size()<<" t "<<clock()/1e6<<endl;
   }
  }
  cerr<<"end "<<id<<" ";for(auto c:cnt)cerr<<c<<" ";cerr<<" new "<<sixes.size()<<" t "<<clock()/1e6<<endl;
}
