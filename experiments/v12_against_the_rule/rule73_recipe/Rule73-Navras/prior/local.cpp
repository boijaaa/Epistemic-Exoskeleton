// Relative time j means s-1+j. Bits 0..12 correspond to clocks 0..12.
#include <cassert>
#include <algorithm>
#include <cstdio>
#include <set>
#include <tuple>
#include <string>
using namespace std;
#ifdef NDEBUG
#error Keep checks enabled
#endif
int main(){
 int count=0,peel=0;
 set<tuple<int,int,int,int,int,int>> result;
 for(int z=0;z<531441;z++){
    unsigned a=0,w=0,F[8],D[8]; int x=z;
    for(int i=1;i<=12;i++,x/=3){
      a|=unsigned(x%3==0)<<i;w|=unsigned(x%3==2)<<i;
    }
    for(int j=0;j<8;j++){
      F[j]=a;D[j]=w;
      unsigned g=~(a|w)&8190u;
      w=(a&((a<<1)^(a>>1)))&8190u;
      a=g|((j+1)%2);
    }
    if(!(F[3]&F[6]&2))continue;
    ++count;
    auto c=[&](int j,int i){return ((F[j]>>i)&1)?0:1+int((D[j]>>i)&1);};
    bool b=c(1,1)==2;
    int p=b?1:2; // tau = s-1+p
    assert((F[p-1]&6)==6);
    string S;
    for(int i=1;i<=9;i++)S+=char('0'+c(1,i));
    int u=p+3;
    auto prefix=[&](int j,int limit){
      int n=0;
      while(n<limit && (c(j,n+1)+n+1+j+1)%2==0)n++;
      return n;
    };
    assert(prefix(p,1)==0&&prefix(p+1,1)==0&&prefix(p+2,2)==int(!b));
    int L=prefix(u,7);
    string H=b?"210121":"121210";
    for(int i=1;i<=min(6,L);i++)assert(c(u,i)==H[i-1]-'0');
    const string M=b?"021200":"200021";
    for(int i=1;i<=min(6,L);i++)assert(c(u-1,i)==M[i-1]-'0');
    if(L<=6){
       int m=0;
       while(m<=L+1 && c(u-1,m+1)==M[m%6]-'0')m++;
       assert(m==L+int((L<=3)!=b));
    }
    if(L==7){
       ++peel;
       for(int j=0;j<=6;j++)assert((F[j]>>6&1)==unsigned(j%2));
       assert(c(0,6)==1 && (F[3]&F[6]&128));
       assert((c(1,7)==2)==b);

       assert(S=="001000001"||S=="001000002"||S=="211120211"||S=="211120212");
       assert(prefix(u,6)==6);
       continue;
    }
    assert(1<=L&&L<=6);
    int d=max(c(u,L),c(u,L+1));
    assert(d==c(u,L));
    int g=3*L+1+d;
    const int gaps[2][6]={{5,9,11,15,17,19},{6,8,10,14,18,20}};
    assert(g==gaps[b][L-1]);
    // The two boundary clocks must first fire together after d steps.
    for(int r=0;r<=d;r++)assert((c(u+r,L)==0&&c(u+r,L+1)==0)==(r==d));
    result.emplace(b,L,g,d,c(u,L),c(u,L+1));
 }
 printf("tested 531441 started %d peel %d\n",count,peel);
 for(auto [b,l,g,r,c,d]:result)printf("%c %d %d %d %d %d\n",b?'B':'A',l,g,r,c,d);
}
