// Single black cell. Update original cells, not clocks; mirror at 0.
// Compute the causal cone of x=0..127 up to M+1. Independent of wall formulas.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=512,W=768,H=B/64+3,SIZE=W+2*H+8;
struct Buffers{alignas(64) U a[SIZE],b[SIZE];};
inline U step(U l,U c,U r){return ~(l|c|r)|(c&(l^r));}
int main(int argc,char**argv){
 assert(argc==3);
 int M=stoi(argv[1]); assert(M>0&&M<=100000000);
 vector<U> a(M/64+2048,0),b(a.size()),odd(M+2);
 a[0]=1;
 double start=omp_get_wtime();
 #pragma omp parallel
 {
 Buffers buf;
 for(int t=0;t<=M+1;t+=B){
   // At even t both exteriors are white. Keep enough words for remaining observations.
   int cut=t/64+1,count=min(cut+H+1,5+(M+1-t)/64);
   #pragma omp for schedule(static,1)
   for(int from=0;from<count;from+=W){
     int end=min(from+W,count),lo=max(0,from-H),hi=end+H,len=hi-lo;
     U *x=buf.a,*y=buf.b;
     for(int j=lo;j<hi;j++)x[j-lo]=j<cut?a[j]:0;
     for(int s=0;s<B;s++){
       if(!from && t+s<=M+1){
         U val=0;
         for(int i=0;i<64;i++)val|=((x[i/32]>>(2*(i%32)+1))&1)<<i;
         odd[t+s]=val;
       }
       y[0]=step((x[0]<<1)|((x[0]>>1)&1),x[0],(x[0]>>1)|(x[1]<<63));
       #pragma omp simd
       for(int i=1;i<len-1;i++)
         y[i]=step((x[i]<<1)|(x[i-1]>>63),x[i],(x[i]>>1)|(x[i+1]<<63));
       y[len-1]=0;swap(x,y);
     }
     for(int j=from;j<end;j++)b[j]=x[j-lo];
   }
   #pragma omp single
   {a.swap(b);if(t%1048576==0)cerr<<t<<" "<<omp_get_wtime()-start<<endl;}
 }
 }
 ifstream f(argv[2],ios::binary);assert(f);
 for(int t=0;t<=M;t++){
   U word;f.read((char*)&word,8);assert(f);
   assert((word&(word>>1))==(odd[t+1]&(~U(0)>>1)));
 }
 cout<<"matched J0..62 for t=0.."<<M<<"\n";
}
