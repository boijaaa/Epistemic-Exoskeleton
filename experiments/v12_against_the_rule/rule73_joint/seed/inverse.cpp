// Reverse all phase tests through the exact 7-step maps on the finite room.
// The row starts at x=0, and bit 0 is at the center. m=1 -> t=10.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using Set=__uint128_t;
const U front=1+(1ULL<<8)+(1ULL<<10);
U mask(int n){return (1ULL<<n)-1;}
U successor(U z,int m){
    int w=4*m-4;
    z|=front<<w;
    for(int h=0;h<7;h++){
        U l=(z<<1)|((z>>1)&1),r=z>>1;
        z=(z&(l^r))|~(z|l|r);
    }
    return z&mask(w+4);
}
template<class F> void each(int m,F visit){
    int w=4*m-4;
    if(!w){visit(0);return;}
    U even=mask(w)/3;
    for(U y=even;;y=(y-1)&even){
        if(int(y&1)==m%2){
            U can=((y|(1ULL<<w))>>1)&(y<<1);
            for(U z=can;;z=(z-1)&can){
                visit(y|z);if(!z)break;
            }
        }
        if(!y)break;
    }
}
int main(int argc,char**argv){
    int M=argc>1?stoi(argv[1]):10;
    assert(9<=M&&M<=11);
    ifstream f("../materials/phases.csv");string line;getline(f,line);
    vector<unordered_map<U,Set>> dic(33);
    while(getline(f,line)){
        replace(line.begin(),line.end(),',',' ');
        stringstream s(line);int i,n,t,k;string x;s>>i>>n>>t>>k>>x;
        U v=0;for(int j=0;j<n;j++)v|=U(x[j]-48)<<j;
        dic[n][v]|=Set(1)<<(i-1);
    }
    auto goals=[&](U y){
        Set a=0;
        for(int n=2;n<=32;n+=2){
            if(dic[n].empty())continue;
            for(int j=0;j+n<=4*M-4;j+=2){
                auto i=dic[n].find((y>>j)&mask(n));
                if(i!=dic[n].end())a|=i->second;
            }
        }
        return a;
    };
    cout<<"m,t,states,possible_ids\n";
    unordered_map<U,Set> next;
    for(int m=M-1;m>=1;m--){
        unordered_map<U,Set> here;
        Set u=0;
        each(m,[&](U x){
            U y=successor(x,m);
            Set a=m==M-1?goals(y):next.at(y);
            here[x]=a;u|=a;
        });
        cout<<m<<","<<7*m+3<<","<<here.size()<<",";
        for(int i=0;i<126;i++)if(u>>i&1)cout<<i+1<<" ";
        cout<<endl;next.swap(here);
    }
    U x=1;
    for(int t=0;t<10;t++){
        U l=(x<<1)|((x>>1)&1),r=x>>1;
        x=(x&(l^r))|~(x|l|r);
    }
    assert((x&mask(11))==front);
    Set r=next.at(0);
    cout<<"seed,0,1,";
    for(int i=0;i<126;i++)if(r>>i&1)cout<<i+1<<" ";
    cout<<endl;
    x=0;for(int m=1;m<M;m++)x=successor(x,m);
    assert(goals(x)==r);
}
