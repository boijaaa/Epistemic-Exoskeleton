// Independent audit of the W thresholds and the nested return times.
// Input: little-endian uint64_t firing masks f(0),...,f(N+1).
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <string>
using U=uint64_t;
int main(int argc,char**argv){
    assert(argc==2);
    FILE *fp=fopen(argv[1],"rb");assert(fp);
    fseek(fp,0,SEEK_END);
    long bytes=ftell(fp);assert(bytes%8==0 && bytes>=8*32);
    int N=bytes/8-2;
    std::vector<U> f(N+2);
    rewind(fp);auto got=fread(f.data(),8,N+2,fp);assert(got==f.size());fclose(fp);
    auto black=[&](int s,int j=0){return ((f[s-1]>>(12*j+1))&3)==3;};
    auto wmatch=[&](int t){
        int i=0;
        for(;i<63;i++){
            int a=i+1;
            int c=(f[t]>>a&1)?0:(f[t+1]>>a&1)?1:2;
            if(c!="000220220000"[i%12]-'0')break;
        }
        return i;
    };
    // Any time with 0002 at the start and odd t must be an arrival.
    int last=-1,arrival=-1,n=0,odd=0,even=0;
    for(int t=0;t<=N;t++){
        if((f[t]&14)==14){
            int m=wmatch(t);
            if(t%2 && m>=4){assert(arrival==t);n++;}
            if(m>=12){
                if(t%2){odd++;if(t+3<=N)assert(black(t+1)&&black(t+3));}
                else even++;
            }
        }
        if(t<N && black(t+1)){
            if(last>=0 && t+1-last>3)arrival=t+3;
            last=t+1;
        }
    }
    std::cout<<"N="<<N<<" odd0002="<<n<<" oddW="<<odd<<" evenW="<<even<<"\n";
    int prev=-1,tau=-1,candidates=0,blocks[6]={},sync[6]={},pair[6]={},more[6]={};
    auto row=[&](int t,int i,int n){
        std::string a;
        for(int j=i;j<i+n;j++)a+=(f[t]>>j&1)?'0':(f[t+1]>>j&1)?'1':'2';
        return a;
    };
    int prepared=0,completed=0;
    for(int s=1;s<=N;s++)if(black(s)){
        if(prev>=1 && tau-prev==2){
            int t=tau-3,g=s-tau;
            assert(t%2==1);
            int m=wmatch(t);candidates++;
            if(m>=12)completed++;
            for(int k=1;k<=5;k++){
                assert((m>=12*k)==(g>=36*k-7));
                if(m<12*k)break;
                blocks[k]++;
                int j=k-1;
                assert(black(t+1,j) && black(t+3,j) && !black(t+2,j));
                int end=s-36*j;
                assert(end>tau && black(end,j));
                for(int u=tau+1;u<end;u++)assert(!black(u,j));
                assert((m>=12*k+3)==(g>=36*k+1));
                sync[k]+=m>=12*k+3;
                if(k==1 && m>=15){
                  assert(row(t-3,10,6)=="001001");
                  assert(row(t-2,10,6)=="220220");
                  assert(row(t-1,10,6)=="111111");
                  bool ready=row(t-2,16,6)=="110110";
                  assert((m>=21)==(ready && row(t-2,22,1)!="0"));
                  if(ready){
                    prepared++;
                    std::cout<<"ready T="<<t<<" prior="<<row(t-2,16,7)<<" now="<<row(t,16,9)<<" m="<<m<<" g="<<g<<"\n";
                  }
                }
                if(k<=4){
                    bool fire=(f[t]>>(12*k+9))&1;
                    assert((m>=12*k+9)==(g>=36*k+19 && fire));
                    assert((m>=12*k+12)==(g>=36*k+29));
                    pair[k]+=m>=12*k+9;more[k]+=m>=12*k+12;
                }
            }
        }
        prev=tau;tau=s;
    }
    if(N>=73834393){
      for(auto [t,u]:{std::pair{9680233,73834393},std::pair{15757805,71122581}}){
        for(auto [i,j]:{std::pair{10,15},std::pair{1,15},std::pair{1,20},std::pair{1,21}}){
          int l=0;
          while(l<t && row(t-l,i,j+1-i)==row(u-l,i,j+1-i))l++;
          std::cout<<"same history T="<<t<<","<<u<<" clocks "<<i<<".."<<j<<" length "<<l<<"\n";
        }
      }
    }
    std::cout<<"prepared="<<prepared<<"\n";
    std::cout<<"preceding_gap_2="<<candidates<<" completed_oddW="<<completed<<"\n";
    for(int k=1;k<=5;k++)if(blocks[k]){
        std::cout<<"k="<<k<<" Wk="<<blocks[k]<<" sync="<<sync[k];
        if(k<=4)std::cout<<" pair="<<pair[k]<<" nextW="<<more[k];
        std::cout<<"\n";
    }
}
