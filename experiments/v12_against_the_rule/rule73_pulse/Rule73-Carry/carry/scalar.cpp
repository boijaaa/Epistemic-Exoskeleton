#include <cstdio>
#include <cstdlib>
#include <string>
using namespace std;
const int T=350000; unsigned char A[T+128],B[T+128],*a=A,*b=B;
int main(){a[0]=1;string R;
 int P[4]={};
 string pat[4]={"2111200","211121","2111202111200","211120211121"};
 for(int t=0;t<T;t++){
  R+='0'+(a[1]==0);
  if(t%2 && a[1]==2){
   string x;
   for(int j=1;j<=30;j++)x+='0'+a[j];
   for(int i=0;i<4;i++) if(!P[i]&&x.find(pat[i])==0){P[i]=t;printf("i=%d %d %s\n",i,t,x.c_str());fflush(stdout);}
  }
  if(P[0]&&P[1]&&P[2]&&P[3]&&t>max(max(P[0],P[1]),max(P[2],P[3]))+50)break;
  int r=t/2+16;
  b[0]=1-a[0];
  for(int i=1;i<=r;i++)b[i]=a[i]?a[i]-1:1+((a[i-1]==0)!=(a[i+1]==0));
  b[r+1]=b[r+2]=(t+1)%2;auto tmp=a;a=b;b=tmp;
 }
 for(int i=0;i<4;i++)if(P[i]){int d=5+2*(9*(1+i/2)-5)+3;printf("s=%d d=%d r=%s\n",P[i],d,R.substr(P[i],d+1).c_str());}
}
