// Adapted from Epistemic-Exoskeleton v12 rule73_ascent/orbit/run.cpp. Count complete rows.
// The two time layers are r(t),r(t+1); the next is ~(r(t+1) | (r(t)&(left XOR right))).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=512, W=896, H=B/64+2, SIZE=W+2*H+8;
struct Buffers{ alignas(64) U x[SIZE],y[SIZE],z[SIZE]; };
struct Sample {int ones,adj; U center;};
struct Sum {int f,j;};
int main(int argc,char **argv){
    int N=argc>1?atoi(argv[1]):100000;
    assert(N>2);
    string file=argc>2?argv[2]:"rings.bin";
    int n=N/128+100;
    int nth=omp_get_max_threads();
    vector<Sum> parts(B*nth);
    vector<Sample> rows(N+1);
    vector<int> endpoint(N+1);
    vector<U>a(n,~U(0)),b(n,0),c(n),d(n);a[0]^=1;b[0]=1;
    double base=omp_get_wtime();
    #pragma omp parallel
    {
        Buffers buf;
        for(int t=0;t<=N;t+=B){
            int me=omp_get_thread_num();
            fill(parts.begin()+B*me,parts.begin()+B*(me+1),Sum{});
            int count=(t+B)/128+1;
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
                    int r=t+s, last=r/128;
                    if(r>N)break;
                    if(!from)rows[r].center=x[0];
                    int F=0,J=0;
                    int L=from-lo, R=min(last,end)-lo;
                    #pragma omp simd reduction(+:F,J)
                    for(int i=L;i<R;i++){
                        F+=__builtin_popcountll(x[i]);
                        J+=__builtin_popcountll(x[i]&((x[i]>>1)|(x[i+1]<<63)));
                    }
                    if(from<=last&&last<end){
                        int k=(r/2)%64, j=last-lo; U mask=~U(0)>>(63-k);
                        U pairs=x[j]&((x[j]>>1)|(x[j+1]<<63));
                        F+=__builtin_popcountll(x[j]&mask);
                        J+=__builtin_popcountll(pairs&mask);
                        if(!(r&1)&&r<N)endpoint[r+1]=(pairs>>k)&1;
                    }
                    parts[me*B+s].f+=F;parts[me*B+s].j+=J;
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
                for(int s=0;s<B&&t+s<=N;s++){
                    int r=t+s, F=0,J=0;
                    for(int j=0;j<nth;j++){F+=parts[j*B+s].f;J+=parts[j*B+s].j;}
                    assert((rows[r].center&1)==U(r&1));
                    rows[r].ones+=2*(r/2)+1-2*F+(r&1);
                    if(r<N){rows[r+1].ones=2*J;rows[r+1].adj=4*J-2*endpoint[r+1];}
                }
                if(t%1048576==0)cerr<<t<<" "<<omp_get_wtime()-base<<endl;
            }
        }
    }
    ofstream out(file,ios::binary);out.write((char*)rows.data(),rows.size()*sizeof(Sample));assert(out);
}

