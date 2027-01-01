#include <bits/stdc++.h>
using namespace std;
using U=uint64_t; using V=__uint128_t;
int lowbit(V x){return U(x)?__builtin_ctzll(x):64+__builtin_ctzll(U(x>>64));}
U rev(U x){
 x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
 x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);
 x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);return __builtin_bswap64(x);}
int main(){
 const int N=5501750;
 vector<pair<V,int>> v;
 ifstream f("wall512.bin",ios::binary);assert(f);
 vector<unsigned char> y;
 for(int i=0;i<N;i++){
    U b[8];f.read((char*)b,64);assert(f);
    v.emplace_back((V(rev(b[0]))<<64)|rev(b[1]),i);y.push_back(b[0]&1);
 }
 sort(v.begin(),v.end());
 vector<int> c(N);
 for(int i=1;i<N;i++){
   V x=v[i-1].first^v[i].first;assert(x);
   c[i]=U(x>>64)?__builtin_clzll(U(x>>64)):64+__builtin_clzll(U(x));
   assert(c[i]<=107);
 }
 ofstream log("ladder.csv");log<<"width,distinct,first,second,split_after,first_bit,second_bit,matching_pairs\n";
 for(int d=1;d<=108;d++){
   int p=N,q=N,x=N,z=N,cnt=0,st=0;
   long long count=0;
   for(int i=0;i<=N;i++){
     if(i==N || c[i]<d){
       if(z<q)q=z,p=x;
       count+=1LL*(i-st)*(i-st-1)/2;
       x=z=N;cnt++;st=i;
     }
     if(i<N){
       int a=v[i].second;
       if(a<x)z=x,x=a;else if(a<z)z=a;
     }
   }
   if(q==N){assert(d==108);log<<d<<","<<cnt-1<<",,,,,,0\n";break;}
   int h=0;while(q+h<N && y[p+h]==y[q+h])h++;
   assert(q+h<N && 3*h+1>d);
   log<<d<<","<<cnt-1<<","<<p<<","<<q<<","<<h<<","<<int(y[p+h])<<","<<int(y[q+h])<<","<<count<<"\n";
 }
}
