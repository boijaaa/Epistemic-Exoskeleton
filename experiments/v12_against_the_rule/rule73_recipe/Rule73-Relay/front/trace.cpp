// Recompute the first 64 clocks for each row from t=0 through t=629000.
// Two layers of f, each bit is a firing. No wall or circular boundary.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <vector>
using U=std::uint64_t;
int main(int argc,char**argv){
    assert(argc==2);
    constexpr int N=629000;
    const int n=N/128+3;
    std::vector<U> a(n,~U(0)), b(n,0), z(n);
    std::ofstream out(argv[1], std::ios::binary);
    a[0]^=1; b[0]=1;
    for(int t=0;t<=N;t++){
        assert((a[0]&1)==U(t%2));
        out.write(reinterpret_cast<const char*>(&a[0]),sizeof(U));
        U l=(a[0]<<1)|((a[0]>>1)&1), r=(a[0]>>1)|(a[1]<<63);
        z[0]=~(b[0]|(a[0]&(l^r)));
        for(int i=1;i<n-1;i++){
            U left=(a[i]<<1)|(a[i-1]>>63), right=(a[i]>>1)|(a[i+1]<<63);
            z[i]=~(b[i]|(a[i]&(left^right)));
        }
        a.swap(b); b.swap(z);
    }
    assert(out);
}
