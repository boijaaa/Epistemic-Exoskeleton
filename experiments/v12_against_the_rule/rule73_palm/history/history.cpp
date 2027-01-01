// Time-tiling of the exact seed cone. Based on rule73_ascent/orbit/run.cpp.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=512, W=896, H=B/64+2, SIZE=W+2*H+8;
struct Buffers{ alignas(64) U x[SIZE],y[SIZE],z[SIZE]; };
int main(int argc,char **argv){
    const int N=argc>1?atoi(argv[1]):15758000;
    assert(N>2 && N<1000000000);
    vector<U> center(N+1);
    int n=N/128+W+100;
    vector<U>a(n,~U(0)),b(n,0),c(n),d(n);a[0]^=1;b[0]=1;
    double base=omp_get_wtime();
    #pragma omp parallel
    {
        Buffers buf;
        for(int t=0;t<=N;t+=B){
            int count=min((t+B)/128+2,(N-t)/128+H+4);
            #pragma omp for schedule(static,1)
            for(int from=0;from<count;from+=W){
                int end=min(from+W,count);
                int lo=max(from-H,0),hi=end+H,len=hi-lo;
                U *x=buf.x,*y=buf.y,*z=buf.z;
                for(int i=0;i<len;i++){
                    x[i]=(lo+i>t/128?~U(0):a[lo+i]);
                    y[i]=(lo+i>t/128?0:b[lo+i]);
                }
                for(int s=0;s<B&&t+s<=N;s++){
                    if(!from)center[t+s]=x[0];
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
                if(t%2097152==0)cerr<<t<<" "<<omp_get_wtime()-base<<endl;
            }
        }
    }
    if(argc>=3){ofstream out(argv[2],ios::binary);out.write((char*)center.data(),center.size()*sizeof(U));assert(out);}
    auto j=[&](int i,int t){return t>=0 && ((center[t]>>i)&3U)==3;};
    int top=0,k=0,h=0,P=0,events=0, streak=0,peak=0;
    for(int t=0;t<=N;t++){
        assert((center[t]&1)==U(t%2));
        if(t>0 && (center[t]&2)){if(t%2)k++;else h++;}
        if(t%2==0 && j(1,t) && t+3<=N){
            int r=0;while(r<=62 && j(r,t+3-3*r))r++;
            assert(r<=62);r--;
            if(t){assert(k>0 && h>0 && P+2*(k+h+1)==t && r==(2*h+2+(k==1))/3);events++;}
            streak=(k==2 && h==1)?streak+1:0;
            if(streak>peak){peak=streak;cout<<"(2,1) run "<<peak<<" D_start="<<t-8*peak<<" D_end="<<t<<endl;}
            if(r>top){top=r;cout<<"record "<<r<<" P="<<P<<" k="<<k<<" h="<<h<<" D="<<t<<" arrival="<<t+3<<endl;}
            P=t;k=h=0;
        }
    }
    cout<<"N="<<N<<" complete_after_initial="<<events<<" max_R="<<top<<" max_21_run="<<peak<<endl;
}
