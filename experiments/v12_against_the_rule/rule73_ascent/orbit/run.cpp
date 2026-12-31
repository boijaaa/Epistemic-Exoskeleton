// Record the first 64 clocks in the actual single-seed orbit. No periodic boundary.
// The two time layers are r(t),r(t+1); the next is ~(r(t+1) | (r(t)&(left XOR right))).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=512, W=896, H=B/64+2, SIZE=W+2*H+8;
struct Buffers{ alignas(64) U x[SIZE],y[SIZE],z[SIZE]; };
int main(int argc,char **argv){
    int N=argc>1?atoi(argv[1]):100000;
    assert(N>2);
    string file=argc>2?argv[2]:"rings.bin";
    int n=N/128+100;
    vector<U>a(n,~U(0)),b(n,0),c(n),d(n),rings(N+2);a[0]^=1;b[0]=1;
    double base=omp_get_wtime();
    #pragma omp parallel
    {
        Buffers buf;
        for(int t=0;t<=N;t+=B){
            // During expansion, outside the cone influenced by the center,
            // clock i>floor(t/2) rings at every even time. During contraction
            // keep the backwards cone for clocks 0..63.
            int count=1+(min((t+B+2)/2,64+(N+2-t)/2)+64)/64;
            #pragma omp for schedule(static,1)
            for(int from=0;from<count;from+=W){
                int end=min(from+W,count);
                int lo=max(from-H,0),hi=end+H, len=hi-lo;
                U *x=buf.x,*y=buf.y,*z=buf.z;
                int far=(t/2)/64;
                for(int i=0;i<len;i++){
                    x[i]=(lo+i>far?~U(0):a[lo+i]);
                    y[i]=(lo+i>far?0:b[lo+i]);
                }
                for(int s=0;s<B;s++){
                    if(!from && t+s<=N+1){
                        rings[t+s]=x[0];
                        assert((x[0]&1)==U(s&1));
                    }
                    U left=x[0]<<1|((x[0]>>1)&1);
                    z[0]=~(y[0]|(x[0]&(left^(x[0]>>1|x[1]<<63))));
                    #pragma omp simd
                    for(int i=1;i<len-1;i++){
                        U l=(x[i]<<1)|(x[i-1]>>63), r=(x[i]>>1)|(x[i+1]<<63);
                        z[i]=~(y[i]|(x[i]&(l^r)));
                    }
                    z[len-1]=0;
                    swap(x,y);swap(y,z);
                }
                for(int j=from;j<end;j++){c[j]=x[j-lo];d[j]=y[j-lo];}
            }
            #pragma omp single
            {
                a.swap(c);b.swap(d);
                if(t%1048576==0)cerr<<t<<" "<<omp_get_wtime()-base<<endl;
            }
        }
    }
    // If the extra time falls exactly on a block boundary, take the saved state.
    if((N+1)%B==0)rings[N+1]=a[0];
    ofstream out(file,ios::binary);out.write((char*)rings.data(),rings.size()*sizeof(U));assert(out);
}
