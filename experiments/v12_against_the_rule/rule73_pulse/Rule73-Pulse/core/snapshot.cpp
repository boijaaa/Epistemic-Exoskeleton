// Black if 000, 011, 110. Nonnegative half-axis with mirror at zero.
// Only one machine word of each completed row is stored.
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
using W=uint64_t;
int main(){
#ifdef LONG_RUN
    const int T=8000000;
#else
    const int T=500000;
#endif
    vector<W> a(T/64+10),b(a.size()),trace;
    a[0]=1;
    for(int t=0;t<=T;t++){
        trace.push_back(a[0]);
        int m=t/64+2;
        a[m]=-(W)(t%2);
        for(int j=0;j<m;j++){
            W c=a[j];
            W l=(c<<1)|(j?a[j-1]>>63:((c>>1)&1));
            W r=(c>>1)|(a[j+1]<<63);
            b[j]=(~l&~c&~r)|(~l&c&r)|(l&c&~r);
        }
        b[m]=~a[m];
        a.swap(b);
    }
    auto x=[&](int t,int i){assert(t>=0&&t<=T&&i>=0&&i<64);return int(trace[t]>>i&1);};
    for(int s: {55155,199619}) {
        printf("%d\n",s);
        for(int j=-2;j<=32;++j) {
            for(int k=0;k<=30;++k)printf("%d",x(s+j,k));
            puts("");
        }
    }
}
