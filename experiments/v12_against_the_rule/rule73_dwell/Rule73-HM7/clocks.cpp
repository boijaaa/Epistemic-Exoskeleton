// Independent cross-check. One clock per even site, odd sites reconstructed from the previous rings.
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cassert>
using u=uint64_t;
u window(const u* a,int x){
    unsigned j=x/64,k=x%64;
    return k?(a[j]>>k)|(a[j+1]<<(64-k)):a[j];
}
u expand(u x) {
    x&=0xffffffff; x=(x | x<<16)&0x0000ffff0000ffff;
    x=(x | x<<8)&0x00ff00ff00ff00ff;
    x=(x | x<<4)&0x0f0f0f0f0f0f0f0f;
    x=(x | x<<2)&0x3333333333333333;
    return (x | x<<1)&0x5555555555555555;
}
int main(){
    const int N=5764801;
    std::vector<u> A(N/128+10),B(A.size()),C(A.size());
    u* f=A.data()+1; u* h=B.data()+1; u* old=C.data()+1;
    f[0]=~u(1); f[1]=~u(0);
    FILE* in=fopen("orbit.bin","rb"); assert(in);
    for(int t=0;t<N;t++){
        int q=t/7, m=t/128+2;
        f[m]=f[m+1]=u(0)-!(t&1); h[m]=0;
        old[m]=old[m+1]=(t==0?0:u(0)-(t&1));
        f[-1]=((f[0]>>1)&1)<<63;
        u stored[3];
        if(fread(stored,8,3,in)!=3) return 1;
        int left[]={0,4*q-80,4*q-16};
        for(int i=0;i<3;i++){
            int a=left[i];
            if(a<0){assert(stored[i]==0);continue;}
            u ring=window(f,a/2), prev=window(old,a/2);
            u cells=expand(~ring)|(expand(prev & (prev>>1))<<1);
            if(cells!=stored[i]){printf("Error %d %d %lx %lx diff=%lx\n",t,i,cells,stored[i],cells^stored[i]); return 1;}
        }
        for(int j=0;j<=m;j++){
            u z=f[j], l=z<<1|f[j-1]>>63, r=z>>1|f[j+1]<<63;
            old[j]=~(z|h[j]);
            h[j]=z&(l^r);
        }
        std::swap(f,old);
    }
    fclose(in);
    puts("Independent clock reconstruction OK, 5764801 rows");
}
