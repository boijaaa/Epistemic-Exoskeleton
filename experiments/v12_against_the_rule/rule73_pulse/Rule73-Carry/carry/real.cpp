#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
using namespace std;
using W=uint64_t;
const int T=500000; W A[T/64+128],B[T/64+128],C[T/64+128],D[T/64+128],*a=A,*b=B,*c=C,*d=D;
int main(){
 for(int i=0;i<100;i++)a[i]=~W(0);a[0]--;
 string R;
 int P[4]={};
 string pat[4]={"2111200","211121","2111202111200","211120211121"};
 for(int t=0;t<T;t++){
  R+='0'+int((a[0]>>1)&1);
  if(t%2 && c[0]&2){
   string x;
   for(int j=1;j<=30;j++)x+=(a[0]>>j&1?'0':c[0]>>j&1?'2':'1');
   for(int i=0;i<4;i++) if(!P[i]&&x.find(pat[i])==0){P[i]=t;printf("i=%d %d %s\n",i,t,x.c_str());fflush(stdout);}
  }
  if(P[0]&&P[1]&&P[2]&&P[3]&&t>max(max(P[0],P[1]),max(P[2],P[3]))+50)break;
  int r=t/64+3;
  for(int i=0;i<=r;i++){
   W x=a[i],l=x<<1 | (i?a[i-1]>>63:(a[0]>>1&1)),z=x>>1 | a[i+1]<<63;
   b[i]=~(x|c[i]); d[i]=x&(l^z);
  }
  b[r+1]=b[r+2]=t%2?~W(0):0; d[r+1]=d[r+2]=0;
  swap(a,b);swap(c,d);
 }
 for(int i=0;i<4;i++)if(P[i]){int z=5+2*(9*(1+i/2)-5)+3;printf("s=%d d=%d r=%s\n",P[i],z,R.substr(P[i],z+1).c_str());}
}
