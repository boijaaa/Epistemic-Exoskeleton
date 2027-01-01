// Direct comparison of 64 seed clocks at each time with original Rule 73.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=512,W=1280,H=B/64+8,M=W+2*H;
inline U rule(U x,U l,U r){return ~(l|x|r) | (x&(l^r));}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream input(argv[1],ios::binary|ios::ate);
 auto bytes=input.tellg();
 if(bytes<=0||bytes%8)return 2;
 int N=bytes/8-1;
 input.seekg(0);
 vector<U> ref(N+1);
 if(!input.read(reinterpret_cast<char*>(ref.data()),bytes))return 2;
 vector<U> a(N/64+2*H+W),b(a.size());
 a[0]=1;
 double t0=omp_get_wtime();
 #pragma omp parallel
 {
  alignas(64) U v[M],u[M];
  for(int t=0;t<=N;t+=B){
   int end=(t+B)/64+1;
   #pragma omp for schedule(static,1)
   for(int f=0;f<end;f+=W){
    U *x=v+H,*y=u+H;
    int w=min(W,end-f);
    for(int j=-H;j<w+H;j++)x[j]=(f+j>=0&&f+j<=t/64)?a[f+j]:0;
    for(int s=0;s<B&&t+s<=N;s++){
     int r=t+s;
     if(!f){
       U m=0;
       for(int k=0;k<64;k++)m|=U(1^((x[k/32]>>(2*(k%32)))&1))<<k;
       if(m!=ref[r]){cerr<<"Mismatch "<<r<<endl;exit(1);}
       x[-1]=(x[0]>>1)<<63;
     }
     #pragma omp simd
     for(int i=0;i<w;i++){
       U l=(x[i]<<1)|(x[i-1]>>63), h=(x[i]>>1)|(x[i+1]<<63);
       y[i]=rule(x[i],l,h);
     }
     if(f)for(int i=1-H;i<0;i++)y[i]=rule(x[i],(x[i]<<1)|(x[i-1]>>63),(x[i]>>1)|(x[i+1]<<63));
     for(int i=w;i<w+H-1;i++)y[i]=rule(x[i],(x[i]<<1)|(x[i-1]>>63),(x[i]>>1)|(x[i+1]<<63));
     y[-H]=y[w+H-1]=0;
     swap(x,y);
    }
    copy_n(x,w,b.begin()+f);
   }
   #pragma omp single
   {
    a.swap(b);
    if(t%1048576==0)cerr<<t<<" "<<omp_get_wtime()-t0<<endl;
   }
  }
 }
 cout<<"Verified directly with Rule 73, t=0.."<<N<<", clocks 0..63."<<endl;
}
