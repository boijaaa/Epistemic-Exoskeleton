// Rule 73 half-line of clocks; locally evolve space tiles with a full time halo.
// Each uint64_t contains 64 bits of the inner wall, nearest bit at bit 0.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr int B=7*192, L=768, H=(B+63)/64+2, D=L+2*H+16;
inline int mod3(int x){return (x%3+3)%3;}
U outside(int j,int t){U u=0;for(int b=0;b<64;b++)u|=U(mod3(t-32*j-b/2)==0)<<b;return u;}
static void chunk(U *__restrict n,U *__restrict h,U *__restrict dest,int l,int r){
  n[-1]=(n[0]&2)<<62;
  for(int j=l;j<r;j++){
    U z=n[j], x=(z<<1)|(n[j-1]>>63),y=(z>>1)|(n[j+1]<<63);
    dest[j]=~(z|h[j]);h[j]=z&(x^y);
  }
}
int main(int argc,char**argv){
 assert(argc>=2);int K=atoi(argv[1]);assert(K>100);
 constexpr int N=8;
 vector<array<U,N>> obs(K);
 // Simulate the initial part literally. At stage 7m+3 a is the wall position.
 int m=140; int start=7*m+3;
 vector<int> a(3000,0),b(a);a[0]=1;
 for(int t=0;t<=start;t++){
   if(t%7==3){
    int q=t/7;
    for(int j=0;j<64*N;j++)obs[q][j/64]|=U(a[abs(4*q-5-j)])<<(j%64);
   }
   for(int i=0;i<2999;i++)b[i]=(73>>(4*a[abs(i-1)]+2*a[i]+a[i+1]))&1;
   b[2999]=1-(t&1);
   if(t==start)break;
   swap(a,b);
 }
 const int M=K/32+H+128;
 vector<U> n(M),h(M),nn(M),hh(M);
 int bound=2*m+12;
 for(int i=0;i<bound;i++){
    if(!a[2*i])n[i/64]|=U(1)<<(i%64);
    if(a[2*i]&&b[2*i])h[i/64]|=U(1)<<(i%64);
 }
 FILE* fp=fopen("wall512.bin","wb");assert(fp);
 int done=0;double tm=clock();
 for(;m<K;m+=B/7){
   int t=7*m+3;
   int num=(2*(m+B/7)+12+63)/64;
   int idx=bound/64;
   U low=(1ULL<<(bound%64))-1;
   for(int j=idx;j<num+H+4;j++){
     U use=(j==idx?low:0);
     n[j]=(n[j]&use)|(outside(j,t)&~use);h[j]=(h[j]&use)|(outside(j,t+2)&~use);
   }
   // at t+1..t+B sample odd cells from the previous neighboring rings
   int pieces=(num+L-1)/L;
   #pragma omp parallel for schedule(static)
   for(int tile=0;tile<pieces;tile++){
     alignas(64) U A[D]{},C[D]{},T[D]{};
     int left=tile*L, right=min(left+L,num);
     int off=max(left-H,0),len=right+H-off;
     U *u=A+1,*w=C+1,*v=T+1;
     memcpy(u,&n[off],len*8);memcpy(w,&h[off],len*8);
     for(int s=1;s<=B;s++){
       int l=off?s/64:0,r=len-1-s/64;
       u[r+1]=0;
       chunk(u,w,v,l,r);
       if(tile==pieces-1 && s%7==0 && m+s/7<K && m+s/7>=140){
         int k=m+s/7, p=2*k-3-off*64;
         auto bit=[](const U* z,int i){return int(z[i/64]>>(i%64)&1);};
         for(int block=0;block<N;block++,p-=32){
         U value=0;
         for(int j=0;j<32;j++){
           value|=U(bit(u,p-j)&bit(u,p+1-j))<<(2*j);
           value|=U(1-bit(v,p-j))<<(2*j+1);
         }
         obs[k][block]=value;}
       }
       swap(u,v);
     }
     memcpy(&nn[left],u+(left-off),8*(right-left));memcpy(&hh[left],w+(left-off),8*(right-left));
   }
   n.swap(nn);h.swap(hh);bound=2*(m+B/7)+12;
   int end=min(m+B/7+1,K);
   if(end-done>=100000 || end==K){
      fwrite(obs.data()+done,8*N,end-done,fp);fflush(fp);done=end;
      if(done%500000<101000)cerr<<done<<" cpu "<<(clock()-tm)/CLOCKS_PER_SEC<<endl;
   }
 }
 fclose(fp);
}

