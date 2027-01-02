// Base 12. Unique naming on six rows, six blocks each, exactly two perfect matchings.
// Test whether all 36 blocks can be met by a seven-point transversal.
// Based on the exact cover routines of times_10/core12.cpp.
// g++ -std=c++17 -O3 -march=native transversal.cpp -o transversal
// for i in 0 1 2; do ./transversal "$i"; done
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Bits=uint64_t;
using Row=array<Mask,6>;          // bit i denotes digit i, digit 0 anchors block 0

constexpr Mask all=4095;

constexpr Row match_a={2049,6,24,96,384,1536};
constexpr Row match_b={3,12,48,192,768,3072};
// Restricted-growth strings generate each set partition once.
void enumerate(int i,int k,int h,Row &tmp,vector<Row> &out) {
    if(k+12-i<h) return;
    if(i==12) {
        Row row=tmp;
        for(int j=2;j<h;j++)
            for(int t=j;t>1 && row[t]<row[t-1];t--) swap(row[t],row[t-1]);
        out.push_back(row);
        return;
    }
    for(int t=0;t<k+(k<h);t++) {
        tmp[t]|=1u<<i;
        enumerate(i+1,k+(t==k),h,tmp,out);
        tmp[t]^=1u<<i;
    }
}

// A disconnected pair admits a swap of names away from digit zero.
bool connected(const Row &a,const Row &b) {
    Mask seen=1;
    while(true) {
        Mask old=seen;
        for(auto g:a) if(g&seen) seen|=g;
        for(auto g:b) if(g&seen) seen|=g;
        if(seen==all) return true;
        if(old==seen) return false;
    }
}

// Exact cover. Each unanchored block must have one name; each name must
// occupy every digit once. A state records the still available blocks.
struct State {
    Bits avail[10],rem;
    Mask need[10];
};
struct Test {
    int m,owner[54];
    Mask group[54];
    Bits contain[12],conflict[54],own[10];
    bool alternative(const State &s,bool moved) const {
        if(!s.rem) return moved;
        int least=100,y=-1;
        Bits choices=0;
        Bits many=0,once=0;
        for(int i=0;i<m;i++){many|=once&s.avail[i];once|=s.avail[i];}
        if(once!=s.rem)return false;
        if(many!=once){
          Bits q=(many^once)&-(many^once);
          choices=q;for(int i=0;i<m;i++)if(s.avail[i]&q){y=i;break;}
        }else for(int c=0;c<m && least>1;c++) {
            for(Mask p=s.need[c];p;p&=p-1) {
                Bits v=s.avail[c]&contain[__builtin_ctz(p)];
                int d=__builtin_popcountll(v);
                if(d==0)return false;
                if(d<least){least=d;choices=v;y=c;if(d==1)break;}
            }
        }
        if(y<0) return false;
        Bits expected=choices&own[y],other=choices^expected;
        while(other|expected) {
            Bits q=other?(other&-other):expected;
            other&=~q; expected&=~q;
            int i=__builtin_ctzll(q);
            State t=s;
            t.rem&=~q;
            Bits covered=0;
            for(int c=0;c<m;c++) {
                t.avail[c]&=~q;
                if(c==y) t.avail[c]&=~conflict[i];
                covered|=t.avail[c];
            }
            
            t.need[y]^=group[i];
            if(alternative(t,moved||owner[i]!=y)) return true;
        }
        return false;
    }
    bool unique(array<Row,10> rows,int count) {
        m=count;
        int weight[12]={};
        for(int i=0;i<m;i++)for(auto t:rows[i]){
          int size=__builtin_popcount(t);
          for(Mask v=t;v;v&=v-1)weight[__builtin_ctz(v)]+=size;
        }
        int bit=1<<(max_element(weight,weight+12)-weight);
        for(int i=0;i<m;i++)for(int j=1;j<6;j++)if(rows[i][j]&bit)swap(rows[i][j],rows[i][0]);

        int n=0;
        fill_n(contain,12,0);
        State s{};
        for(int i=0;i<m;i++) {
            s.need[i]=all^rows[i][0];
            own[i]=0;
            for(int j=1;j<6;j++) {
                Mask g=rows[i][j];
                if(!g) continue;
                owner[n]=i;
                group[n]=g;
                Bits bit=1ull<<n;
                own[i]|=bit;
                for(Mask p=g;p;p&=p-1) contain[__builtin_ctz(p)]|=bit;
                n++;
            }
        }
        s.rem=(1ull<<n)-1;
        for(int i=0;i<n;i++) {
            conflict[i]=0;
            for(Mask p=group[i];p;p&=p-1) conflict[i]|=contain[__builtin_ctz(p)];
        }
        for(int i=0;i<m;i++) {
            s.avail[i]=s.rem;
            for(Mask p=rows[i][0];p;p&=p-1) s.avail[i]&=~contain[__builtin_ctz(p)];
        }
        return !alternative(s,false);
    }
};

array<Row,10> rows;
Test test;
bool extend(const Row &p,int d) {
    for(int i=d-1;i>=0;i--) if(!connected(rows[i],p)) return false;
    rows[d]=p;
    return test.unique(rows,d+1);
}

#include <map>
#include <random>
#include <chrono>
string ps(Row p) {
    string s;
    for(auto g:p) {
        if(g) s+=' ';
        for(int i=0;i<12;i++) if(g>>i&1) s+="0123456789AB"[i];
    }
    return s;
}
int ns(Row p) {int n=0;for(auto g:p) n+=__builtin_popcount(g)==1; return n;}
using Perm = array<int,12>;
Row permute(const Row&p,const Perm&a){
    Row q={};
    for(int k=0;k<6;k++)for(auto v=p[k];v;v&=v-1)q[k]|=1<<a[__builtin_ctz(v)];
    for(int k=1;k<6;k++)if(q[k]&1)swap(q[0],q[k]);sort(q.begin()+1,q.end());return q;
}

vector<Row> six;
void init(){
 Row tmp{};
 enumerate(0,0,6,tmp,six);
 if(six.size()!=1323652)throw runtime_error("partition count");
 rows[0]=match_a;rows[1]=match_b;
}
double cputime(){return double(clock())/CLOCKS_PER_SEC;}
struct Fast5{
    using U=uint32_t;
    static constexpr U allGroups=(1u<<25)-1;
    U bycol[12],conflict[25],occ[25];
    struct State{
        U av[5],need[5],rem;
    };
    bool alt(const State&s,bool moved){
        if(!s.rem)return moved;
        U once=s.av[0],many=0;
        for(int i=1;i<5;i++) {
          many |= once&s.av[i]; once|=s.av[i];
        }
        if(once!=s.rem)return false;
        int y=-1;U choices=0;
        if(once^many){
          U q=(once^many)&-(once^many);
          choices=q;for(int i=0;i<5;i++)if(s.av[i]&q){y=i;break;}
        }else{
          int k=10;
          for(int c=0;c<5&&k>1;c++)for(U p=s.need[c];p;p&=p-1){
            U v=s.av[c]&bycol[__builtin_ctz(p)];
            int d=__builtin_popcount(v);
            if(!d)return false;
            if(d<k){k=d;choices=v;y=c;if(d==1)break;}
          }
        }
        U expected=choices&(31u<<(5*y)),other=choices^expected;
        while(other|expected){
          U q=other?other&-other:expected;
          other&=~q;expected&=~q;
          int j=__builtin_ctz(q);
          State t=s;
          t.rem&=~q;t.need[y]^=occ[j];
          for(int c=0;c<5;c++)t.av[c]&=~q;
          t.av[y]&=~conflict[j];
          if(alt(t,moved||j/5!=y))return true;
        }
        return false;
    }
    bool unique(){
        int a=0,best=0;
        for(auto u:rows[3])for(auto v:rows[4])if((u&v)&&__builtin_popcount(u)+__builtin_popcount(v)>best){best=__builtin_popcount(u)+__builtin_popcount(v);a=u&v;}
        a&=-a;
        State s{};s.rem=allGroups;
        fill_n(bycol,12,0);
        int t=0;
        for(int i=0;i<5;i++)for(auto g:rows[i]){
            if(g&a){s.need[i]=all^g;continue;}
            occ[t]=g;
            for(U x=g;x;x&=x-1)bycol[__builtin_ctz(x)]|=1u<<t;
            t++;
        }
        for(int j=0;j<25;j++){
            U z=0;
            for(U x=occ[j];x;x&=x-1)z|=bycol[__builtin_ctz(x)];
            conflict[j]=z;
        }
        for(int c=0;c<5;c++){
            U z=0;
            for(U x=all^s.need[c];x;x&=x-1)z|=bycol[__builtin_ctz(x)];
            s.av[c]=s.rem&~z;
        }
        return !alt(s,false);
    }
}fast;

#include <cassert>
const int W=600;
using V=array<Bits,W>;
V ban[4096];
vector<Row> H;
vector<V> done,adj;
vector<vector<int>>idx;
vector<Perm> aut;
int w,n;
long long ptests=0,tchecks=0,qchecks=0,won=0,edges=0;
bool check(int i,int j){
 if(!(done[i][j>>6]>>(j&63)&1)){
   rows[2]=H[i];rows[3]=H[j];ptests++;
   bool ok=test.unique(rows,4);edges+=ok;
   for(auto t=0;t<int(idx[i].size());t++){
      int a=idx[i][t],b=idx[j][t];
      done[a][b>>6]|=1ULL<<(b&63); done[b][a>>6]|=1ULL<<(a&63);
      if(ok){adj[a][b>>6]|=1ULL<<(b&63); adj[b][a>>6]|=1ULL<<(a&63);}
   }
   return ok;
 }
 return adj[i][j>>6]>>(j&63)&1;
}
bool tri(int i,int j,int k){
 rows[2]=H[i];rows[3]=H[j];rows[4]=H[k];tchecks++;
 return fast.unique();
}
int main(int argc,char**argv){
 init();
 set<int>s;
 // Complements of transversals are independent in the alternating cycle.
 for(int i=0;i<4096;i++)if(__builtin_popcount(i)==5&&!(i&((i<<1)|(i>>11)))){
   int m=i;
   for(int j=0;j<12;j++)for(int d:{1,11}){
    int t=0;for(int k=0;k<12;k++)if(i>>k&1)t|=1<<((j+d*k)%12);m=min(m,t);
   }
   s.insert(m);
 }
 if(argc!=2||s.size()!=3)throw runtime_error("supply orbit 0, 1 or 2");
 int id=stoi(argv[1]);if(id<0||id>2)throw runtime_error("invalid orbit");cout<<"orbits "<<s.size()<<endl;
 int a=*next(s.begin(),id);
 for(int j=0;j<12;j++)for(int d:{1,11}){
    Perm A;int t=0;for(int k=0;k<12;k++){A[k]=(j+d*k)%12;if(a>>k&1)t|=1<<A[k];}if(t==a)aut.push_back(A);
 }
 for(auto r:six){
   if(!ns(r)||ns(r)>4)continue;
   bool good=true;for(auto g:r)if(!(g&~a))good=false;
   if(good&&extend(r,2))H.push_back(r);
 }
 sort(H.begin(),H.end(),[](auto p,auto q){if(ns(p)!=ns(q))return ns(p)<ns(q);return p<q;});
 n=H.size();w=(n+63)/64;cout<<"S "<<a<<" size "<<n<<" sym "<<aut.size()<<endl;assert(w<=W);
 done.resize(n);adj.resize(n);idx.resize(n);
 map<Row,int> keys;
 for(int i=0;i<n;i++){
   keys[H[i]]=i;Mask u[32]={};for(int k=1;k<32;k++){int x=u[k]=u[k&(k-1)]|H[i][1+__builtin_ctz(k)];ban[x][i>>6]|=1ULL<<(i&63);}
 }
 for(int i=0;i<n;i++){
    for(auto &A:aut)idx[i].push_back(keys.at(permute(H[i],A)));
    Mask u[32]={};for(int k=1;k<32;k++){int x=u[k]=u[k&(k-1)]|H[i][1+__builtin_ctz(k)];for(int j=0;j<w;j++)done[i][j]|=ban[x][j];}
 }
 // Four added nonmatchings require at least four distinct singletons.
 // At most seven are available, so some added row has exactly one.
 // Choose that row first and find triangles among the compatible later rows.
 for(int i=0;i<n&&ns(H[i])==1;i++){
    if(i%100==0)cout<<i<<" "<<ptests<<" "<<edges<<" "<<tchecks<<" "<<qchecks<<" "<<won<<" "<<cputime()<<endl;
    if(*min_element(idx[i].begin(),idx[i].end())<i)continue;
    vector<int> cand;
    for(int j=i+1;j<n;j++)if(check(i,j))cand.push_back(j);
    vector<vector<int>>active(cand.size());
    for(int b=0;b<int(cand.size());b++){
       int j=cand[b];
       for(int c=b+1;c<int(cand.size());c++){
         int k=cand[c];
         if(ns(H[j])+ns(H[k])>5)break;
         if(!check(j,k))continue;
         for(int d:active[c])if(binary_search(active[b].begin(),active[b].end(),d)){
           int h=cand[d];
           if(ns(H[h])+ns(H[j])+ns(H[k])>6)continue;
           if(!tri(i,h,j)||!tri(i,h,k)||!tri(i,j,k)||!tri(h,j,k))continue;
           rows[5]=H[i];qchecks++;
           if(test.unique(rows,6)){
             won++;cout<<"found "<<won<<endl;for(int f=0;f<6;f++)cout<<ps(rows[f])<<endl;
           }
         }
         active[c].push_back(b);
       }
    }
 }
 if(won)throw runtime_error("eligible six-row family found");
 cout<<"DONE "<<ptests<<" "<<edges<<" "<<tchecks<<" "<<qchecks<<" "<<won<<" "<<cputime()<<endl;
}
