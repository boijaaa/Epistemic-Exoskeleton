// Exact-cover counter adapted from Carry-57/twelve/count.cpp, arbitrary block lists.
// Input V (bitmask), m (number of colors), n (number of blocks), n masks.
#include <bits/stdc++.h>
using namespace std;
using B=uint64_t;
using M=uint16_t;
struct State {
    B avail[11],rem;
    M need[11];
};
struct Test {
    int m;
    M group[64];
    B contain[12],conflict[64],own[11];

    __int128_t nodes=0;
    void choose(State& s,int y,B q,int i) const{
       s.rem^=q;
       s.need[y]^=group[i];
       for(int c=0;c<m;c++)s.avail[c]&=~q;
       s.avail[y]&=~conflict[i];
    }
    __int128_t countCovers(State &s) {
      __int128_t acc=0;
      while(s.rem){
        nodes++;
        B seen=0,many=0;
        for(int c=0;c<m;c++){
            many|=seen&s.avail[c];seen|=s.avail[c];
        }
        if(seen!=s.rem)return acc;
        if(many!=seen){
           B only=seen^many,q=only&-only;
           int y=0;while(!(s.avail[y]&q))y++;
           int i=__builtin_ctzll(q);
           choose(s,y,q,i);continue;
        }
        int least=100,y=-1;
        B choices=0;
        for(int c=0;c<m && least>1;c++) {
            for(M p=s.need[c];p;p&=p-1) {
                B v=s.avail[c]&contain[__builtin_ctz(p)];
                int d=__builtin_popcountll(v);
                if(d==0) return acc;
                if(d<least) {
                    least=d; choices=v; y=c;
                    if(d==1) break;
                }
            }
        }
        if(y<0) return acc;
        B expected=choices&own[y],other=choices^expected;
        while(other|expected) {
            B q=other?(other&-other):expected;
            other&=~q; expected&=~q;
            int i=__builtin_ctzll(q);
            if(!(other|expected)){choose(s,y,q,i);break;}
            State t=s;
            choose(t,y,q,i);
            acc+=countCovers(t);assert(acc<=LLONG_MAX);
        }
      }
      return 1+acc;
    }

    __int128_t direct(M V,int colors,vector<M> H){
        m=colors;int costs[12]={},degree[12]={};
        assert(colors<=10 && V<=4095);
        for(M g:H){
            assert(g && (g&V)==g);
            int d=__builtin_popcount(g);
            for(M p=g;p;p&=p-1){
                int a=__builtin_ctz(p);
                costs[a]+=d*d;
                degree[a]++;
            }
        }
        for(int p=0;p<12;p++)assert(degree[p]==(V>>p&1)*colors);
        int anchor=1<<(max_element(costs,costs+12)-costs);
        vector<M> pins;
        int n=0;
        fill_n(contain,12,0);
        fill_n(own,11,0);
        State s{};
        for(M g:H){
            if(g&anchor){pins.push_back(g);continue;}
            assert(n<63);
            group[n]=g;
            for(M p=g;p;p&=p-1)contain[__builtin_ctz(p)]|=1ull<<n;
            n++;
        }
        s.rem=(1ull<<n)-1;
        for(int i=0;i<n;i++){
            conflict[i]=0;
            for(M p=group[i];p;p&=p-1) conflict[i]|=contain[__builtin_ctz(p)];
        }
        for(int i=0;i<m;i++){
            s.need[i]=V^pins.at(i);
            s.avail[i]=s.rem;
            for(M p=pins[i];p;p&=p-1)s.avail[i]&=~contain[__builtin_ctz(p)];
        }
        return countCovers(s);
    }
};
int main(){
    Test obj;
    int V,m,n;
    while(cin>>V>>m>>n){
        vector<M> H(n);
        for(M&g:H)cin>>g;
        auto t=obj.direct(V,m,H);assert(t>=0 && t<=LLONG_MAX);cout<<(long long)t<<endl;
    }
}
