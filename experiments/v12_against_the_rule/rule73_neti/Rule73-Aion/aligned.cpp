// Independent search for an aligned power in ALL samples 19..27.
// Bin by the prefix ending at the first 13-fold power.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using V=__uint128_t;
V low(int d){return (V(1)<<d)-1;}
int main(){
 const int N=5501750, D=108, n=27, L=13, K=n-1-L;
 ifstream f("wall512.bin",ios::binary);assert(f);
 vector<V>a(N); vector<V> sorted;
 for(V& x:a) {U b[8];f.read((char*)b,64);assert(f);x=((V(b[1])<<64)|b[0])&low(D);}
 sorted=a; sort(sorted.begin(), sorted.end());assert(adjacent_find(sorted.begin(),sorted.end())==sorted.end());
 cout<<"W108 distinct "<<sorted.size()<<endl;
 // For each block size separately use the earliest occurrence of a K-power.
 // When the true power is later, its required common prefix at step s
 // contains the same prefix ending at this earlier (s-L)-power.
 for(int p=1;p*K<D;p++){
   vector<pair<V,int>> cand;
   for(int i=0;i<N;i++){
     V z=~(a[i]^(a[i]>>p))&low(D-p);
     V good=z;
     int r=(K-1)*p;
     for(int bit=1;bit<r && good;bit*=2)good&=good>>min(bit,r-bit);
     if(!good)continue;
     int j=U(good)?__builtin_ctzll(good):64+__builtin_ctzll(U(good>>64));
     int d=j+K*p;
     if(d<D)cand.emplace_back((V(1)<<d)|(a[i]&low(d)),i);
   }
   sort(cand.begin(),cand.end());
   long long nb=0;array<long long,n+1> count{};
   for(int v=0,e=0;v<(int)cand.size();v=e){
     e=v+1;while(e<(int)cand.size()&&cand[v].first==cand[e].first)e++;
     if(e-v<2)continue;
     V id=cand[v].first;int d=U(id>>64)?127-__builtin_clzll(U(id>>64)):63-__builtin_clzll(U(id));
     V prefix=id&low(d);
     for(int h=v+1;h<e;h++){
       int b=cand[h].second;
       for(int i=h-1;i>=v;i--){
         int q=b-cand[i].second;if(n*q>b)break;
         nb++;
         int t=n-2;
         for(;t>=19;t--){
           V x=a[b-(n-t)*q];
           if((x^prefix)&low(d-(n-1-t)*p))break;
           count[t]++;
         }
         if(t<19)cout<<"survivor "<<b<<" "<<q<<" "<<p<<" "<<d<<endl;
       }
     }
   }
   cout<<"block "<<p<<" eligible_rows "<<cand.size()<<" pairs "<<nb;
   for(int t=n-2;t>=19;t--)cout<<" s"<<t<<"="<<count[t];
   cout<<endl;
 }
}
