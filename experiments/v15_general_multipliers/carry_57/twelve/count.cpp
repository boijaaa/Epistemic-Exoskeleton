// Adapted from v0.15 times_10/core12.cpp. Count every solution with one anchored column.
// Compile using g++ -O3 -std=c++17 count.cpp -o count.  Run ./count < groups.txt
#include <bits/stdc++.h>
using namespace std;
using B=uint64_t;
using M=uint16_t;
using Row=array<M,6>;
using Sys=array<Row,10>;
bool connected(const Row&a,const Row&b){
 M v=1;
 while(1){
  M q=v;
  for(M g:a)if(g&v)v|=g;
  for(M g:b)if(g&v)v|=g;
  if(v==4095)return true;
  if(v==q)return false;
 }
}
struct State {
    B avail[11],rem;
    M need[11];
};
struct Test {
    int m;
    M group[64];
    B contain[12],conflict[64],own[11];

    long long nodes=0;
    void choose(State& s,int y,B q,int i) const{
       s.rem^=q;
       s.need[y]^=group[i];
       for(int c=0;c<m;c++)s.avail[c]&=~q;
       s.avail[y]&=~conflict[i];
    }
    long long countCovers(State &s) {
      long long acc=0;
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
            acc+=countCovers(t);
        }
      }
      return 1+acc;
    }
    long long countNames(const Sys &R,int count) {
        Sys rows;
        int costs[12]={};
        for(int i=0;i<count;i++)for(M g:R[i]){
            int d=__builtin_popcount(g);
            for(int v=g;v;v&=v-1)costs[__builtin_ctz(v)]+=d*d;
        }
        int best=max_element(costs,costs+12)-costs;
        cerr<<"Anchor digit "<<best<<endl;
        for(int i=0;i<count;i++){
            rows[i]=R[i];
            for(int j=1;j<6;j++)if(rows[i][j]&(1<<best))swap(rows[i][0],rows[i][j]);
        }
        sort(rows.begin(),rows.begin()+count,[](const Row&a,const Row&b){return __builtin_popcount(a[0])>__builtin_popcount(b[0]);});

        m=count;
        int n=0;
        fill_n(contain,12,0);
        State s{};
        for(int i=0;i<m;i++) {
            s.need[i]=4095^rows[i][0];
            own[i]=0;
            for(int j=1;j<6;j++) {
                M g=rows[i][j];
                if(!g) continue;

                group[n]=g;
                B bit=1ull<<n;
                own[i]|=bit;
                for(M p=g;p;p&=p-1) contain[__builtin_ctz(p)]|=bit;
                n++;
            }
        }
        s.rem=(1ull<<n)-1;
        for(int i=0;i<n;i++) {
            conflict[i]=0;
            for(M p=group[i];p;p&=p-1) conflict[i]|=contain[__builtin_ctz(p)];
        }
        for(int i=0;i<m;i++) {
            s.avail[i]=s.rem;
            for(M p=rows[i][0];p;p&=p-1) s.avail[i]&=~contain[__builtin_ctz(p)];
        }
        return countCovers(s);
    }
};


int main(){
    Sys P{};
    string s;
    int blocks=0;
    for(int i=0;i<10;i++){
        if (!getline(cin,s)) return 1;
        stringstream f(s);
        int j=0, seen=0;
        while(f>>s){
            if(j==6) return 1;
            for(char c:s){
                size_t d=string("0123456789AB").find(c);
                if(d>=12||(seen&(1<<d))) return 1;
                P[i][j]|=1<<d;
                seen|=1<<d;
            }
            j++;
        }
        if(seen!=4095||j<5) return 1;
        blocks+=j;
        for(int a=0;a<i;a++)if(!connected(P[i],P[a]))return 1;
    }
    if(blocks!=57)return 1;
    Test t;
    cout << "Pairwise connected, groups = "<<blocks<<", namings = "<<t.countNames(P,10)<<endl;
}
