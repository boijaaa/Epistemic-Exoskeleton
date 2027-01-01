#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr int B=7*192, L=768, H=(B+63)/64+2, D=L+2*H+16;
static void chunk(U *__restrict n,U *__restrict h,U *__restrict dest,int l,int r){
  n[-1]=(n[0]&2)<<62;
  for(int j=l;j<r;j++){
    U z=n[j], x=(z<<1)|(n[j-1]>>63),y=(z>>1)|(n[j+1]<<63);
    dest[j]=~(z|h[j]);h[j]=z&(x^y);
  }
}
int main(int argc,char **argv){
 int N=argc>1?atoi(argv[1]):12000000;
 assert(N>0 && N%2==0);
 int M=N/128+H+128;
 vector<U>n(M,~U(0)),h(M),nn(M),hh(M);
 n[0]^=1;
 FILE *fp=fopen("center.bin","wb");assert(fp);
 int best=0,prev=0,events=0;
 for(int t=0;t<N;t+=B){
   array<array<U,2>,B/2> block;
   int num=(t+B)/128+2, pieces=(num+L-1)/L;
   for(int j=t/128+1;j<=num+H;j++) n[j]=~U(0),h[j]=0;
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
       if(!tile && (s&1))block[s/2]={v[0],w[0]};
       swap(u,v);
     }
     memcpy(&nn[left],u+(left-off),8*(right-left));memcpy(&hh[left],w+(left-off),8*(right-left));
   }
   n.swap(nn);h.swap(hh);
   int end=min(N-t,B)/2;
   for(int j=0;j<end;j++){
      U v=block[j][0];assert((v&1)&&~v&&!(v&block[j][1]));
      int k=__builtin_ctzll(~v);
      if(!prev||prev==1){events++;if(k>best){best=k;cout<<"record "<<t+2*j+1<<" "<<k<<" "<<4*k-1<<" events "<<events<<endl;}}
      else assert(k==prev-1);
      prev=k;
   }
   assert(fwrite(block.data(),16,end,fp)==(unsigned)end);
   if(t/1000000!=(t+B)/1000000||t+B>=N){fflush(fp);cout<<"through "<<min(t+B,N)<<" collisions "<<events<<" best "<<best<<endl;}
 }
 fclose(fp);
}
