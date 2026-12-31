// Record the first 64 clocks in the actual single-seed orbit. No periodic boundary.
// The two time layers are r(t),r(t+1); the next is ~(r(t+1) | (r(t)&(left XOR right))).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=512, W=896, H=B/64+2, SIZE=W+2*H+8;
struct Buffers{ alignas(64) U x[SIZE],y[SIZE],z[SIZE]; };
int main(int argc,char **argv){
    const bool no_wall=argc>3 && string(argv[3])=="direct";
    int N=argc>1?atoi(argv[1]):100000;
    assert(N>=8192&&N<=300000000);
    string file=argc>2?argv[2]:"rings.bin";
    int n=N/128+2048;
    U ext[12][3]={};int table[12]={5,3,1,10,9,8,5,12,4,10,6,2};
    for(int t=0;t<12;t++)for(int j=0;j<3;j++)for(int k=0;k<64;k++)
      ext[t][j]|=U(1^((table[(t-2*(64*j+k)-2+480)%12]>>(t%4))&1))<<k;
    int last=-1,mx=0;
    vector<U>a(n,~U(0)),b(n,0),c(n),d(n),rings(N+2);a[0]^=1;b[0]=1;
    double base=omp_get_wtime();
    #pragma omp parallel
    {
        Buffers buf;
        for(int t=0;t<=N;t+=B){
            // Use w73 beyond wall at large t, keep backwards cone for first 64 clocks.
            int cut=(no_wall||t<32768)?t/128+1:2*t/7/64+2;
            int count=min(cut+H+1,4+(N+2-t)/128);
            #pragma omp for schedule(static,1)
            for(int from=0;from<count;from+=W){
                int end=min(from+W,count);
                int lo=max(from-H,0),hi=end+H, len=hi-lo;
                U *x=buf.x,*y=buf.y,*z=buf.z;
                for(int i=0;i<len;i++){
                    int j=lo+i;
                    if(j<cut){x[i]=a[j];y[i]=b[j];}
                    else if(no_wall||t<32768){x[i]=~U(0);y[i]=0;}
                    else {assert(128*j+128<t);x[i]=ext[t%12][j%3];y[i]=ext[(t+1)%12][j%3];}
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
                for(int u=t;u<=min(N,t+B-1);u++)if((rings[u]&6)==6){
                    if(last>=0&&u+1-last>mx){mx=u+1-last;cerr<<"gap "<<mx<<" "<<last<<" "<<u+1<<endl;}
                    last=u+1;
                }
                if(t%1048576==0)cerr<<t<<" "<<omp_get_wtime()-base<<endl;
            }
        }
    }
    // If the extra time falls exactly on a block boundary, take the saved state.
    if((N+1)%B==0)rings[N+1]=a[0];
    ofstream out(file,ios::binary);out.write((char*)rings.data(),rings.size()*sizeof(U));assert(out);
}

