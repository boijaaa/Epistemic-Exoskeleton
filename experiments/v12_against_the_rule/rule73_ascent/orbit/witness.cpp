// Verify the witness directly by ECA rule 73 (black=1).
// Direct check of the first positive-side chain of 6 gaps.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int block=320,tile=1024,halo=block/64+2;
static inline U step(U left,U mid,U right){return (mid&(left^right))|~(mid|left|right);}
int main(int argc,char**argv){
    const int N=7694386, X=3341500;
    string witness;
    vector<U> a(N/64+160,0),b(a.size());a[0]=1;
    #pragma omp parallel
    {
        alignas(64) U P[tile+halo*2+2],Q[tile+halo*2+2];
        for(int t=0;t<=N;t+=block){
            int n=min(t+block,X+100+N-t)/64+3;
            #pragma omp for schedule(static,1)
            for(int w=0;w<n;w+=tile){
                int start=max(w-halo,0),end=min(n,w+tile),len=end+halo-start;
                U *p=P,*q=Q;
                for(int i=0;i<len;i++)p[i]=(i+start>t/64?0:a[i+start]);
                for(int j=0;j<block;j++){
                    if(t+j==N && w<=X/64 && X/64<end){
                        for(int x=X;x<=X+72;x++)
                           witness+=char('0'+((p[x/64-start]>>(x%64))&1));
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
    assert(witness.size()==73);
    for(int i=0;i<=72;i++)assert(witness[i]==char('0'+int(i%12==0)));
    cout<<N<<" "<<X<<" "<<witness<<endl;
}
