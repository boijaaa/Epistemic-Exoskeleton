// Independent verification from raw Rule 73 cells at the four witness times.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <string>
#include <vector>
using namespace std;
using W=uint64_t;
int main() {
    const int time[4]={163,361,55155,199619};
    const int nmax=time[3]+38;
    const char *expect[4]={"2111200","2111211","2111202111210","2111202111200"};
    vector<W> a(nmax/64+10),b(a.size()),trace;
    a[0]=1;
    for(int t=0;t<=nmax;t++){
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
    auto white=[&](int t,int x){return !(trace[t]>>x&1);};
    for(int j=0;j<4;j++){
        int s=time[j],n=1+j/2,k=9*n-5;
        string w,r;
        for(int i=1;i<=6*n+1;i++){
            int u=0;
            while(u<=2&&!white(s+u,2*i))u++;
            assert(u<3);
            w+='0'+u;
        }
        for(int t=s;t<=s+5+2*k+3;t++)r+=char('0'+white(t,2));
        assert(w==expect[j]);
        string predicted="001001";
        for(int i=0;i<k;i++)predicted+="01";
        predicted+="001";
        assert(r==predicted);
        printf("%d %s %s x=%d %s\n",s,w.c_str(),r.c_str(),12*n,white(s,12*n)?"white":"black");
    }
}
