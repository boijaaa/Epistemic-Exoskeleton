#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
int main(int argc,char**argv){
 for(int k=1;k<=16;k++){
   int n=2*k; U mask=(1ULL<<n)-1, even=mask/3;
   auto r=[&](U s){return (s>>1)|(s<<(n-1)&mask);};
   auto l=[&](U s){return (s<<1&mask)|(s>>(n-1));};
   auto f=[&](U s){return ((l(s)^r(s))&s)|(~(s|l(s)|r(s))&mask);};
   unordered_set<U> visited; set<U> canon;
   int count=0,phase=0;
   U e=even;
   while(true){
      U ok=l(e)&r(e);
      for(U h=ok;;h=(h-1)&ok){
        U a=e|h;
        if(!visited.count(a)){
         vector<U> path;
         for(;visited.insert(a).second;a=f(a))path.push_back(a);
         if(find(path.begin(),path.end(),a)!=path.end()){
            U b=a;int per=0;
            do{b=r(b);per++;}while(b!=a);
            if(per==n || (per==1&&k==1)){
              set<U> orb;U b=a;int t=0;
              do{
               for(int i=0;i<k;i++){orb.insert(b);b=r(r(b));}
               b=f(b);t++;
              }while(b!=a);
              a=*orb.begin(); if(canon.insert(a).second){count++;phase+=orb.size();cout<<n<<" "<<per<<" "<<t<<" "<<orb.size()<<" ";for(int i=0;i<n;i++)cout<<((a>>i)&1);cout<<"\n";}
            }
         }
        }
        if(!h)break;
      }
      if(!e)break;
      e=(e-1)&even;
   }
   cerr<<n<<" count "<<count<<" states "<<phase<<" all "<<visited.size()<<endl;
 }
}
