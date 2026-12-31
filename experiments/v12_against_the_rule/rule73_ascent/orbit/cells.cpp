// Verify the witness directly by ECA rule 73 (black=1).
// Uses no clock law. Compare white even cells x=0,2,...,62 at EVERY step.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int block=320,tile=1024,halo=block/64+2;
static inline U step(U left,U mid,U right){return (mid&(left^right))|~(mid|left|right);}
int main(int argc,char**argv){
    int N=argc>1?atoi(argv[1]):15757900;
    string file=argc>2?argv[2]:"rings.bin";
    vector<U> ref(N+1);
    ifstream in(file,ios::binary);
    in.read((char*)ref.data(),sizeof(U)*ref.size());assert(in);
    vector<U> a(N/64+160,0),b(a.size());a[0]=1;
    #pragma omp parallel
    {
        alignas(64) U P[tile+halo*2+2],Q[tile+halo*2+2];
        for(int t=0;t<=N;t+=block){
            int n=min(t+block,63+N-t)/64+3;
            #pragma omp for schedule(static,1)
            for(int w=0;w<n;w+=tile){
                int start=max(w-halo,0),end=min(n,w+tile),len=end+halo-start;
                U *p=P,*q=Q;
                for(int i=0;i<len;i++)p[i]=(i+start>t/64?0:a[i+start]);
                for(int j=0;j<block;j++){
                    if(!w && t+j<=N){
                        U bits=0;
                        for(int x=0;x<32;x++)bits|=((~p[0]>>(2*x))&1)<<x;
                        assert(bits==(ref[t+j]&0xffffffffU));
                    }
                    q[0]=step((p[0]<<1)|((p[0]>>1)&1),p[0],(p[0]>>1)|(p[1]<<63));
                    #pragma omp simd
                    for(int i=1;i<len-1;i++)
                        q[i]=step((p[i]<<1)|(p[i-1]>>63),p[i],(p[i]>>1)|(p[i+1]<<63));
                    q[len-1]=0;
                    swap(p,q);
                }
                copy(p+w-start,p+end-start,b.begin()+w);
            }
            #pragma omp single
            {
                a.swap(b);
                if(t%1280000==0)cerr<<t<<endl;
            }
        }
    }
    cout<<"rule 73, exact agreement from 0 through "<<N<<", clocks 0..31"<<endl;
}
