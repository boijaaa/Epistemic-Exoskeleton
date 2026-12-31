// C++17. Cover all center prefixes of width 7 (plus clock 0).
#include <cstdio>
#include <algorithm>
#include <cassert>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
int main(){
    constexpr int T=90000;
    std::vector<unsigned char> a(T+16), b(T+16);
    int first[6561]={};
    a[0]=1;
    for(int t=0;t<=T;t++){
        int w=0;
        for(int i=0;i<8;i++)w=w*3+a[i];
        if (!first[w]){ first[w]=t+1; std::printf("%d %d\n",t,w); }
        b[0]=1-a[0];
        for(int i=1;i<=t+9;i++) b[i]=a[i]?a[i]-1:1+((a[i-1]==0)!=(a[i+1]==0));
        b[t+10]=b[t+11]=(t+1)%2;
        std::swap(a,b);
    }
}
