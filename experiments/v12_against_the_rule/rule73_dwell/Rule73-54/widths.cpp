// Independent full-width control: nearest cell is the high bit, add three unknowns per step.
// Grow from known input to 1030 cells with ones before stepping. The exterior is fixed.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using V=unsigned __int128;
inline U seven(V a){
 for(int i=0;i<7;i++) a=~(a|(a>>1)|(a>>2))|((a>>1)&(a^(a>>2)));
 return (U)a;
}
unsigned forecast(const U* x,int width,const char* truth){
 // Last 1030 bits of the 1088-bit region will be relevant. High bits nearest the wall.
 U a[18];
 int k=(1088-width)/64,r=(1088-width)%64;
 fill_n(a,k,~U(0)); copy(x+k,x+17,a+k);a[k]|=(U(1)<<r)-1;
 int first=0;
 for(int h=1;h<=343;h++){
    a[17]=0x501; // low-to-high: 10000000101
    for(int j=(58+3*(h-1))/64;j<=16;j++){
       V b=(V(a[j+1])<<64)|a[j];
       // The output at offset i uses inputs i-3..i+11, so shift results 3 to the left.
       U res=seven(b);
       a[j]=res;
    }
    int j0=(58+3*(h-1))/64;
    for(int j=16;j>=j0;j--) a[j]=a[j]<<3 | (j==j0?0:a[j-1]>>61);
    if(!first && (a[16]>>63)!=truth[h]) first=h;
 }
 return first+1024*(a[16]>>63);
}
int main(){
 constexpr int N=1323886;
 vector<array<U,17>> x(N);vector<char> y(N);vector<uint16_t> out(N-343);
 FILE*f=fopen("wall.bin","rb");assert(f);
 if(fread(x.data(),sizeof(x[0]),N,f)!=N)return 1;
 for(int i=0;i<N;i++) y[i]=x[i][16]>>63;
 fclose(f);
 #pragma omp parallel for schedule(dynamic,128)
 for(int i=0;i<N-343;i++)out[i]=forecast(x[i].data(),371,&y[i]);
 f=fopen("width371.bin","wb");assert(f);
 if(fwrite(out.data(),2,out.size(),f)!=out.size())return 2;
 return fclose(f);
}
