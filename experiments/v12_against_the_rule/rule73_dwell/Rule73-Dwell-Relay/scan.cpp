// One row per wall step. 1088 sites from 4m-1092 to 4m-5, low bits first.
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
#include <cstdlib>
using u=uint64_t;
static u window(const u* a,int x){
    unsigned j=x>>6, k=x&63;
    return k? (a[j]>>k)|(a[j+1]<<(64-k)):a[j];
}
int main(){
    constexpr int N=7*(823543+500000+343);
    std::vector<u> v(N/64+6), w(v.size());
    u* __restrict a=v.data()+1;
    u* __restrict b=w.data()+1;
    a[0]=1;
    FILE* fp=fopen("wall.bin","wb"); assert(fp);
    for(int t=0;t<N;t++){
        int q=t/7, m=t/64+1;
        a[m]=a[m+1]=u(0)-(t&1);
        a[-1]=((a[0]>>1)&1)<<63;
        if(t%7==3){
            u row[17]={};
            int start=4*q-1092;
            for(int j=0;j<17;++j){
                int x=start+64*j;
                if(x>=0)row[j]=window(a,x);
                else for(int i=0;i<64;i++){
                    int z=std::abs(x+i);
                    row[j]|=u(z>t?(t&1):((a[z/64]>>(z%64))&1))<<i;
                }
            }
            assert((a[0]&1)==!(t&1));
            if(q>=1)assert((window(a,4*q-4)&63)==1);
            if(fwrite(row,8,17,fp)!=17)return 1;
        }
        for(int j=0;j<m;j++){
            u c=a[j],l=c<<1|a[j-1]>>63,r=c>>1|a[j+1]<<63;
            b[j]=~(l|c|r)|(c&(l^r));
        }
        if(t%64==63)b[m]=~a[m]^((a[m-1]>>63)^(a[m]&1));
        { u* tmp=a; a=b; b=tmp; }
    }
    return fclose(fp);
}
