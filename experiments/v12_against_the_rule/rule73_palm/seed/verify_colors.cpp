// Parallel direct Rule 73 check of black-cell and adjacent-black counts in [-t,t].
// g++ -O3 -march=native -mprefer-vector-width=512 -fopenmp verify_colors.cpp -o verify_colors
// OMP_NUM_THREADS=6 ./verify_colors long.bin
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
struct Row { int32_t black,adj; U unused; };
static_assert(sizeof(Row)==16);
struct Count { int black,adj; };
constexpr int B=512,W=1280,H=B/64+8,M=W+2*H;
inline U rule(U x,U l,U r){return ~(l|x|r) | (x&(l^r));}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream input(argv[1],ios::binary|ios::ate);
 auto bytes=input.tellg();
 if(bytes<=0||bytes%16)return 2;
 int N=bytes/16-1;
 input.seekg(0);
 vector<Row> ref(N+1);
 if(!input.read(reinterpret_cast<char*>(ref.data()),bytes))return 2;
 int nth=omp_get_max_threads();
 vector<Count> parts(B*nth);
 vector<U> a(N/64+2*H+W),b(a.size());
 a[0]=1;
 double t0=omp_get_wtime();
 #pragma omp parallel
 {
  alignas(64) U v[M],u[M];
  int me=omp_get_thread_num();
  Count* sum=&parts[me*B];
  for(int t=0;t<=N;t+=B){
   fill(sum,sum+B,Count{});
   int end=(t+B)/64+1;
   #pragma omp for schedule(static,1)
   for(int f=0;f<end;f+=W){
    U *x=v+H,*y=u+H;
    int w=min(W,end-f);
    for(int j=-H;j<w+H;j++)x[j]=(f+j>=0&&f+j<=t/64)?a[f+j]:0;
    for(int s=0;s<B&&t+s<=N;s++){
     int r=t+s, last=r/64-f;
     int n=min(w,max(last,0));
     if(!f)x[-1]=(x[0]>>1)<<63;
     U F=0,J=0;
     #pragma omp simd reduction(+:F,J)
     for(int i=0;i<n;i++){
      U l=(x[i]<<1)|(x[i-1]>>63), h=(x[i]>>1)|(x[i+1]<<63);
      F+=__builtin_popcountll(x[i]);
      J+=__builtin_popcountll(x[i]&h);
      y[i]=rule(x[i],l,h);
     }
     if(last>=0&&last<w){
      U z=x[last]&(~U(0)>>(63-(r&63)));
      F+=__builtin_popcountll(z);
      J+=__builtin_popcountll(z&(z>>1));
     }
     sum[s].black+=int(2*F)-(!f&&bool(x[0]&1));
     sum[s].adj+=int(2*J);
     if(f)for(int i=1-H;i<0;i++)y[i]=rule(x[i],(x[i]<<1)|(x[i-1]>>63),(x[i]>>1)|(x[i+1]<<63));
     for(int i=n;i<w+H-1;i++)y[i]=rule(x[i],(x[i]<<1)|(x[i-1]>>63),(x[i]>>1)|(x[i+1]<<63));
     y[-H]=y[w+H-1]=0;
     swap(x,y);
    }
    copy_n(x,w,b.begin()+f);
   }
   #pragma omp single
   {
    a.swap(b);
    for(int s=0;s<B&&t+s<=N;s++){
     int F=0,J=0;
     for(int i=0;i<nth;i++){F+=parts[i*B+s].black;J+=parts[i*B+s].adj;}
     if(F!=ref[t+s].black||J!=ref[t+s].adj){
      cerr<<"Mismatch t="<<t+s<<" colors="<<F<<","<<J<<" reference="<<ref[t+s].black<<","<<ref[t+s].adj<<endl;exit(1);
     }
    }
    if(t%1048576==0)cerr<<t<<" "<<omp_get_wtime()-t0<<endl;
   }
  }
 }
 cout<<"Direct Rule 73 colors, t=0.."<<N<<", inclusive interval [-t,t].\n"
     <<N+1<<" black counts and "<<N+1<<" adjacent-black counts matched.\n"
     <<"Final row: black="<<ref[N].black<<", adjacent="<<ref[N].adj<<".\n";
}
