// g++ -O3 -march=native -std=c++17 replay.cpp -o replay && ./replay
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
using u=uint64_t;
static u window(const u* a,int x){
    if(x<0) return 0;
    unsigned j=x>>6, k=x&63;
    return k? (a[j]>>k)|(a[j+1]<<(64-k)):a[j];
}
int main(){
    constexpr int N=5764801;
    std::vector<u> v(N/64+6), w(v.size());
    u* a=v.data()+1;
    u* b=w.data()+1;
    a[0]=1;
    FILE* out=fopen("suffixes.bin","wb"); assert(out); FILE* fp=fopen("snapshots.bin","wb"); assert(fp);
    for(int t=0;t<N;t++){
        int q=t/7, m=t/64+1;
        a[m]=a[m+1]=u(0)-(t&1); // all-white background alternates
        a[-1]=((a[0]>>1)&1)<<63; // mirror at x=0
        const u row[]={a[0],window(a,4*q-80),window(a,4*q-16)};
        assert((row[0]&1)==!(t&1));
        if(t>=10 && t%7==3 && q>=4) assert(((row[2]>>12)&63)==1);
        if(t%7==3){
            uint16_t suffix=0;
            if(q<4){for(int j=0;j<10;j++){int x=4*q-14+j; suffix|=((a[0]>>(x<0?-x:x))&1)<<j;}}
            else suffix=(row[2]>>2)&1023;
            if(fwrite(&suffix,2,1,out)!=1) return 1;
        }
        if(t==1253430 || t==1253773) if(fwrite(a,sizeof(u),m,fp)!=(size_t)m) return 1;
        for(int j=0;j<m;j++){
            u c=a[j], l=c<<1|a[j-1]>>63, r=c>>1|a[j+1]<<63;
            b[j]=~(l|c|r) | (c & (l^r)); // 000, 011, 110
        }
        if(t%64==63){
            u c=a[m];
            b[m]=~c ^ ( (a[m-1]>>63) ^ (c&1) );
        }
        std::swap(a,b);
    }
    return fclose(out)||fclose(fp);
}
