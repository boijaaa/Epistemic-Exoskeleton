// Extract centered and co-moving ring bits, using the complete single-seed light cone.
// Bit i in the row = ring of clock i, cell 2i is white. t=7m+3.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Sample { U c,w; };
U read_bits(const vector<U>& a,int i) {
    int k=i/64,r=i%64;
    return r ? ((a[k]>>r)|(a[k+1]<<(64-r))) : a[k];
}
int main(int argc,char **argv) {
    int M=argc>1?atoi(argv[1]):1000000;
    int N=7*M+3;
    vector<U> a(N/128+10,~U(0)),b(N/128+10,0),c(a.size());
    a[0]^=1; b[0]=1;
    ofstream out(argc>2?argv[2]:"bits.bin",ios::binary);
    ofstream small("sample.csv");
    small<<"m,t,center_hex,wall_hex\n";
    for(int t=2;t<=N;t++){
        int h=(t/2)/64;
        U bg=(t&1)?0:~U(0);a[h+1]=bg;b[h+1]=~bg;c[h+1]=bg;
        U *x=a.data(),*y=b.data(),*z=c.data();
        for(int i=0;i<=h;i++){
            U l=(x[i]<<1)|(i==0?((x[0]>>1)&1):(x[i-1]>>63));
            U r=(x[i]>>1)|(x[i+1]<<63);
            z[i]=~(y[i]|(x[i]&(l^r)));
        }
        a.swap(b);b.swap(c);
        if(t%7!=3||t<227)continue;
        int m=t/7;
        Sample s={b[0],read_bits(b,2*m-64)};
        assert((s.c&1)==U(t%2));
        assert((read_bits(b,2*m-2)&15)==14);
        out.write((char*)&s,sizeof s);
        if(m<40 || m%10000==0 || m==M)small<<m<<","<<t<<","<<hex<<s.c<<","<<s.w<<dec<<"\n";
    }
    assert(out.good());
}
