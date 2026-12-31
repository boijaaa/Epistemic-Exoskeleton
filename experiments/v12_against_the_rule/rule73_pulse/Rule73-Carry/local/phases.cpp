// C++17. Exact coverage by time mod 28, origin-only seed, 9 clocks.
#include <vector>
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
int main() {
    constexpr int P=28, n=9, N=19683, T=28836;
    std::vector<unsigned char> a(T+16), b(T+16), seen(P*N);
    a[0]=1;
    int count=0;
    for(int t=0; t<=T; ++t) {
        int fw=0,bw=0;
        // Reflection at 0. Positions beyond t have the uniform exterior value.
        for(int i=1-n;i<=t+n;i++) {
            int c=a[std::abs(i)];
            fw=(fw*3+c)%N;
            bw=(bw+N*c)/3;
            if(i>=0) {
                for(int z:{fw,bw}) {
                    int k=(t%P)*N+z;
                    if(!seen[k]){ ++count; seen[k]=1; }
                }
            }
        }
        if (count==5470*P) { assert(t==T); break; }
        b[0]=1-a[0];
        for(int i=1;i<=t+n;i++)
            b[i]=a[i]? a[i]-1 : 1+((a[i-1]==0)!=(a[i+1]==0));
        b[t+n+1]=b[t+n+2]=(t+1)%2;
        std::swap(a,b);
    }
    assert(count==5470*P);
    for(int t=1;t<P;t++)
        assert(std::equal(seen.begin(),seen.begin()+N,seen.begin()+N*t));
    std::printf("All %d words occur at each of %d time phases by step %d.\n",count/P,P,T);
}
