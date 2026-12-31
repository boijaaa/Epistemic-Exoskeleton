#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
// state interleaving (lo = ring, hi = cooldown 2); bits per clock vector
const U FULL=0xffffffffULL;
inline U step(U a){
 U r=a&FULL,v=a>>32;
 return (~(r|v)&FULL) | ((r&((r<<1)^(r>>1)))<<32);
}
inline U crop(U a,int d,int w){
 U z=((1ULL<<w)-1);
 return (a>>d)&(z|(z<<32));
}
inline U enc(int a,int j){return a==1?0ULL:1ULL<<(j+(a?32:0));}
inline int val(U a,int j){return ((a>>j)&1)?0:1+int((a>>(32+j))&1);}
int main(){
 const int W=22;
 // Start from the m=14 row. The first six known clocks of the wall suffice.
 int M=(W+6)/2,H=2*M-1, time=7*M+3;assert(H>=W+3);
 int L=time+30;
 vector<int>A(L),C(L);A[0]=1;for(int s=0;s<time;s++){for(int i=0;i<L;i++)C[i]=A[i]?A[i]-1:1+((A[abs(i-1)]==0)^(A[(i+1)%L]==0));A.swap(C);}
 U seed=0,wall=0;for(int i=0;i<W;i++)seed|=enc(A[H-W+i],i);
 for(int i=0;i<6;i++)wall|=enc(A[H+i],i+W+2);
 U ext[9]={};for(int i=0;i<9;i++)ext[i]=enc(i%3,0)|enc(i/3,1);
 unordered_set<U> seen; vector<U> Z{seed}; seen.insert(seed);
 int hits[7][2][2][11]={};
 for(size_t p=0;p<Z.size();p++){
  U a=(Z[p]<<2)|wall,b=a;
  // Let d=m-3n. The prefix ends at h+1-2d. Its right tail has 2d clocks.
  for(int q=0;q<7;q++){
   int lo=(q+1)/2;
   int parity=(q>0);
   for(int d=0;d<=10;d++){
    int k=W+1-2*d;
    if(d>0)parity^=1^(val(b,k+3)&1)^(val(b,k+4)&1);
    for(int j=0;j<2;j++){
     const char *pat=j?"211120":"001000";
     int i=lo;
     while(i<=k && val(b,i+2)==pat[(2*d+60-W-2+i)%6]-48)i++;
     if(i>k)hits[q][j][parity][d]++;
    }
   }
   b=step(b);
  }
  for(int j=0;j<9;j++){
    U b=a|ext[j];
    for(int t=0;t<7;t++)b=step(b);
    U z=crop(b,4,W);
    if(seen.insert(z).second) Z.push_back(z);
  }
 }
 cout<<"# W H time states "<<W<<" "<<H<<" "<<time<<" "<<Z.size()<<endl;
 cout<<"# q pattern C minD  d0 d1 ... d10"<<endl;
 for(int t=0;t<7;t++)for(int j=0;j<2;j++)for(int c=0;c<2;c++){
   int d=0;while(d<=10&&!hits[t][j][c][d])d++;
   cout<<t<<" "<<(j?"211120":"001000")<<" "<<c<<" "<<d<<" ";
   for(int k=0;k<=10;k++)cout<<" "<<hits[t][j][c][k];
   cout<<endl;
 }
}
