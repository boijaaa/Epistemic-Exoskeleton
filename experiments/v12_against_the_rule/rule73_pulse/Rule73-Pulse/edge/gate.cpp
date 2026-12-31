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
 const int W=26;
 // Sample at 7M+3. Use 12 fixed wall clocks for M>=16.
 int M=(W+6)/2,H=2*M-1, time=7*M+3;assert(H>=W+3);
 int L=time+30;
 vector<int>A(L),C(L);A[0]=1;for(int s=0;s<time;s++){for(int i=0;i<L;i++)C[i]=A[i]?A[i]-1:1+((A[abs(i-1)]==0)^(A[(i+1)%L]==0));A.swap(C);}
 U seed=0,wr=0,wv=0;for(int i=0;i<W;i++)seed|=enc(A[H-W+i],i);
 for(int i=0;i<12;i++){
  wr|=U(A[H+i]==0)<<(i+W+2);
  wv|=U(A[H+i]==2)<<(i+W+2);
 }
 U ext[9]={};for(int i=0;i<9;i++)ext[i]=enc(i%3,0)|enc(i/3,1);
  const int K=1<<25;
 vector<U> seen(K); vector<U> Z;Z.reserve(15000000);
 auto add=[&](U x){
  unsigned i=unsigned((x*0x7dc321f8877acdefULL)>>39);
  while(seen[i]){if(seen[i]==x+1)return;i=(i+1)&(K-1);}
  assert(Z.size()<K-1);seen[i]=x+1;Z.push_back(x);
 };
 add(seed);
 int hits[7][4][8][2]={};
 struct Match{U mask=0,w=0;int dt;};
 struct Case{Match m[4];int q,j,d,kind;};
 vector<Case> checks;
 for(int q=0;q<7;q++)for(int kind=0;kind<4;kind++)for(int d=0;d<=6;d++){
  if(kind==2&&d==0)continue; int j=kind>0;
  int t=q+7,k=W+3-2*d;
  Case c{};c.kind=kind;c.q=q;c.j=j;c.d=d;
  for(int z=0;z<4;z++){
   auto& a=c.m[z];a.dt=t-(z==0?0:z==1?j:j+3);
   int l=(a.dt+1)/2;
   int edge=k-(z<=1?0:2-j);if(kind==3&&z)edge-=z==1?6:1;
   const char *w=z==0?(j?"211120":"001000"):z==1?(j?"000001":"001000"):(j?"010010100100":"001111111001");
   for(int i=l;i<=edge;i++){
    a.mask|=0x100000001ULL<<(i+2);
    a.w|=enc(w[(i-k+59+(z==3?6:0))%(z<2?6:12)]-'0',i+2);
   }
   if(z==0&&kind==2){a.mask|=0x100000001ULL<<(k+3);a.w|=enc(0,k+3);}
   if(z==0&&kind==3)a.w&=~(0x100000001ULL<<(k+2));
  }
  checks.push_back(c);
 }
 for(size_t p=0;p<Z.size();p++){
  U a=Z[p]<<2;
  U r=(a&FULL)|wr,v=(a>>32)|wv;
  U B[14];
  for(int i=0;i<14;i++){
   B[i]=(r&FULL)|(v<<32);
   U nr=~(r|v);v=r&((r<<1)^(r>>1));r=nr;
  }
  for(auto& c:checks){
   auto pass=[&](int i){auto e=c.m[i];return (B[e.dt]&e.mask)==e.w;};
   if(pass(0)&&pass(1)&&(pass(2)||pass(3))){
    int par=c.d^(c.q>0)^(c.kind==3);
    for(int i=W+6-2*c.d;i<=W+5;i++)par^=val(B[c.q+7],i);
    hits[c.q][c.kind][c.d][par&1]++;
   }
  }
  r=B[7]&FULL;v=B[7]>>32;
   const U mask=((1ULL<<W)-1);
  U base=((r>>4)&mask)|(((v>>4)&mask)<<32);
  
  for(int j=0;j<9;j++){
    U b=a|ext[j];
    for(int t=0;t<7;t++)b=step(b);
    U z=crop(b,4,2);
    add((base&~0x300000003ULL)|z);
  }
 
 }

 cout<<"states "<<Z.size()<<endl;
 for(int q=0;q<7;q++)for(int j=0;j<4;j++)for(int c=0;c<2;c++){
  cout<<q<<" "<<j<<" "<<c<<" ";for(int d=0;d<=6;d++)cout<<hits[q][j][d][c]<<" ";cout<<endl;
 }
}
