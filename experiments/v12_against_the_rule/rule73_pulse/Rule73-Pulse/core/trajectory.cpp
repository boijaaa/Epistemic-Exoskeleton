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
    auto block=[&](int s,int j,int isB) {
        int i=j*12,u=s+1-isB;
        return x(u,i+3)&&x(s,i+6)&&x(u,i+9)&&!x(s,i+12);
    };
    int tau=-1,ng=0,maxG[2]={},first[2][6]={};
    map<pair<int,int>,int> F;
    map<pair<int,int>,int> once;
    set<int> mods[2];
    for(int end=1;end<=T;end++){
        if(!x(end,3))continue;
        if(tau<0){assert(end==1);tau=end;continue;}
        int g=end-tau,B=tau%2,s=tau-1+B,q=(g+3)/18;
        int M=0;
        while(M<5&&block(s,M,B))M++;
        assert(M<5); // include first failed block in the recorded window
        for(int j=1;j<=M;j++) if(!first[B][j])first[B][j]=s;
        ++ng; ++F[{B,g}];
        if(g>3)mods[B].insert(g%18);
        maxG[B]=max(maxG[B],g);
        if(g%18==14){
            int n=q+1,c=x(tau-2,12*n+3);
            assert(B && c==1-x(s,12*n));
            if(!once.count({n,c})){
                once[{n,c}]=tau;
                printf("tau %d end %d gap %d n %d carry %d M %d\n",tau,end,g,n,c,M);
            }
            q+=c;
        }
        assert(M==q);
        for(int i=0;i<2*M;i++){
            for(int j=0;j<4;j++)assert(x(tau+j,6*i+3)==int(j==0));
        }
        if(M)assert(s>=21*M+25);
        if(tau+3<=T){
            auto lane=[&](int i){
                int j=6*i+3;
                return x(tau,j)&&!x(tau+1,j)&&!x(tau+2,j)&&!x(tau+3,j);
            };
            int width=0;
            while(lane(width))width++;
            assert(width==(g+4)/9);
            for(int i=0;i<width;i++){
                int h=g-9*i;
                for(int j=0;j<=h;j++)assert(x(tau+j,6*i+3)==int(j==0||j==h));
            }
            if(g==32 && B && once.at({2,x(tau-2,27)})==tau){
                printf("readout ");
                for(int i=1;i<=8;i++)printf("%d",x(tau,3*i));
                printf(" returns");
                for(int i=0;i<width;i++)printf(" %d",g-9*i);
                puts("");
            }
        }
        tau=end;
    }
    // Both readouts on every odd row before the last black time have
    // automatically been considered whenever their first block is present.
    assert((mods[0]==set<int>{1,5,9,11,15,17}));
    assert((mods[1]==set<int>{0,2,6,8,10,14}));
    printf("T %d complete %d last %d\n",T,ng,tau);
    for(int B:{0,1}){
        printf("branch %c maxGap %d\n",'A'+B,maxG[B]);
        for(int j=1;j<=5;j++)if(first[B][j])printf("first %d %d\n",j,first[B][j]);
        for(auto [p,n]:F)if(p.first==B)printf("g %d count %d\n",p.second,n);
    }
}
