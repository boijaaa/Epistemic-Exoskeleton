// Find long runs of black cells with exactly 11 whites in each intervening gap.
// Same orbit as run.cpp, expanding cone only. Search the NONNEGATIVE half.
// R(t) is the white indicator of even cells. Odd cells can only be black
// between two black even cells. Thus the bits 0 11111 0 certify one gap.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=320, W=576, H=B/64+7, SIZE=W+2*H+8;
struct Buffers{ alignas(64) U x[SIZE],y[SIZE],z[SIZE],match[SIZE]; };
struct Record{
    U cnt[65]={},pos[65];
    Record(){fill(pos,pos+65,~U(0));}
    void note(int k,int t,int x){
        assert(k<64);
        U p=(U(t)<<32)+x;
        cnt[k]++;pos[k]=min(pos[k],p);
    }
};
int main(int argc,char**argv){
    int N=argc>1?atoi(argv[1]):2500000;
    assert(N>0 && N<100000000);
    int n=N/128+100;
    vector<U>a(n,~U(0)),b(n,0),c(n),d(n);a[0]^=1;b[0]=1;
    Record total;
    double base=omp_get_wtime();
    #pragma omp parallel
    {
        Buffers buf;Record rec;
        for(int t=0;t<=N;t+=B){
            int count=1+(t+B+1)/128;
            #pragma omp for schedule(static,1)
            for(int from=0;from<count;from+=W){
                int end=min(from+W,count),lo=max(from-H,0),hi=end+H,len=hi-lo;
                U *x=buf.x,*y=buf.y,*z=buf.z,*match=buf.match;
                for(int i=0;i<len;i++){
                    x[i]=lo+i>t/128?~U(0):a[lo+i];
                    y[i]=lo+i>t/128?0:b[lo+i];
                }
                for(int s=0;s<B && t+s<=N;s++){
                    U left=x[0]<<1|((x[0]>>1)&1);
                    z[0]=~(y[0]|(x[0]&(left^(x[0]>>1|x[1]<<63))));
                    #pragma omp simd
                    for(int i=1;i<len-1;i++){
                        U l=(x[i]<<1)|(x[i-1]>>63), r=(x[i]>>1)|(x[i+1]<<63);
                        z[i]=~(y[i]|(x[i]&(l^r)));
                    }
                    z[len-1]=0;
                    // "starts" is a gap of 6 clocks. Test for at least 4 gaps.
                    U any=0;
                    #pragma omp simd reduction(|:any)
                    for(int i=from-lo;i<end-lo;i++){
                        U m=x[i],nx=x[i+1];
                        U f=(m>>1)|(nx<<63),two=f&((m>>2)|(nx<<62));
                        U four=two&((m>>3)|(nx<<61))&((m>>4)|(nx<<60));
                        U starts=(~m)&four&((m>>5)|(nx<<59))&~((m>>6)|(nx<<58));
                        U b2=starts&(starts>>6);
                        // Recompute shifted masks across words for starts near word ends.
                        U top=(nx>>1)&(nx>>2)&(nx>>3)&(nx>>4)&(nx>>5)&~nx&~(nx>>6);
                        b2|=starts&(top<<58);
                        U b4=b2&((b2>>12)|((top&(top>>6))<<52));
                        match[i]=b4;any|=b4;
                    }
                    if(any) for(int i=from-lo;i<end-lo;i++){
                        for(U p=match[i];p;p&=p-1){
                            int j=i*64+__builtin_ctzll(p),origin=(lo*64+j);
                            auto white=[&](int h){return (x[h/64]>>(h%64))&1;};
                            int k=0;
                            for(;k<64;k++){
                                int h=j+6*k;
                                if(2*(origin+6*k+6)>t+s)break;
                                bool ok=!white(h)&&!white(h+6);
                                for(int q=1;q<=5;q++)ok&=white(h+q);
                                if(!ok)break;
                            }
                            if(k>=4)rec.note(k,t+s,2*origin);
                        }
                    }
                    swap(x,y);swap(y,z);
                }
                for(int j=from;j<end;j++){c[j]=x[j-lo];d[j]=y[j-lo];}
            }
            #pragma omp single
            {
                a.swap(c);b.swap(d);
                if(t%320000==0)cerr<<t<<" "<<omp_get_wtime()-base<<endl;
            }
        }
        #pragma omp critical
        for(int i=4;i<64;i++){
            total.cnt[i]+=rec.cnt[i];total.pos[i]=min(total.pos[i],rec.pos[i]);
        }
    }
    cout<<"N "<<N<<"\n# exact_right_gaps starts first_t first_x\n";
    for(int k=4;k<64;k++)if(total.cnt[k])
        cout<<k<<" "<<total.cnt[k]<<" "<<(total.pos[k]>>32)<<" "<<(total.pos[k]&0xffffffffU)<<endl;
}
