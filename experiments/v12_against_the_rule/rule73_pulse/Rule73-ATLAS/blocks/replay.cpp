#include <cstdio>
#include <cstdint>
#include <algorithm>
using namespace std;
using W=uint64_t;
const int T=500000; W A[T/64+128],B[T/64+128],C[T/64+128],D[T/64+128],*a=A,*b=B,*c=C,*d=D;
int main(){
 for(int i=0;i<100;i++)a[i]=~W(0);a[0]--;
 W prev=0;
 for(int t=0;t<T;t++){
  if(t%2){
   int w=0,z=0,k=0;
   for(int j=1;j<=12;j++){
    w=w*3+(a[0]>>j&1?0:c[0]>>j&1?2:1);
    z=z*4+2*((prev>>(j-1)&3)==3)+!(a[0]>>j&1);
    k=k*4+2*((a[0]>>(j-1)&3)==3)+((a[0]|c[0])>>j&1);
   }
   printf("%d %d %d %d\n",t,w,z,k);
  }
  prev=a[0];
  int r=t/64+3;
  for(int i=0;i<=r;i++){
   W x=a[i],l=x<<1 | (i?a[i-1]>>63:(a[0]>>1&1)),z=x>>1 | a[i+1]<<63;
   b[i]=~(x|c[i]); d[i]=x&(l^z);
  }
  b[r+1]=b[r+2]=t%2?~W(0):0; d[r+1]=d[r+2]=0;
  swap(a,b);swap(c,d);
 }
}
