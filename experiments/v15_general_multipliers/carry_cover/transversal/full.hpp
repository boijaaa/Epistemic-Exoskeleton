// Rigid six-row systems on twelve points with a transversal of size seven.
// Adapted from boijaaa/Epistemic-Exoskeleton v0.15 times_10/core12.cpp.
// Adapted for the A-first and B-first branches of the one-matching test.
#pragma once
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
vector<Row>six;
double cputime(){return double(clock())/CLOCKS_PER_SEC;}
Row base={127,128,256,512,1024,2048};
vector<Row> as;
vector<Row> pool;
void mk(int left,int last,int j,Row r,int s){
 if(!left){
   sort(r.begin()+1,r.end());as.push_back(r);return;
 }
 if(j==6)return;
 for(int k=j==0?0:1;k<=left&&k<=last;k++){
    auto t=r;t[j]|=(1<<s)*((1<<k)-1);mk(left-k,j? k:5,j+1,t,s+k);
 }
}
// T={0,...,6}. Meeting all blocks is equivalent to connectedness
// with base, which has the full T block and five outside singletons.
void initmega(){
 Row r={};enumerate(0,0,6,r,six);
 rows[0]=base;mk(5,5,0,Row{3,4,8,16,32,64},7);
 for(auto p:six)if(connected(base,p))pool.push_back(p);
}
// 0 = perfect matching, 1 = A, 2 = B, larger values for multiple singletons.
int kind(const Row&p){
 int t=0,q=0;for(int g:p){ int n=__builtin_popcount(g&127),m=__builtin_popcount(g>>7);if(n==2)q=m;if(n==1&&!m)++t;}
 if(!t)return 0;
 if(t==1)return q==0?1:2;
 return t+1;
}
vector<Perm> symmetry(const Row&p){
 vector<Perm> out;Perm z; for(int i=0;i<12;++i)z[i]=i;
 do{
   do{
     if(permute(p,z)==p)out.push_back(z);
   }while(next_permutation(z.begin()+7,z.end()));
 }while(next_permutation(z.begin(),z.begin()+7));
 return out;
}
#include <cassert>
#include <unordered_map>
vector<Row> V; vector<int> sing, doub, trip;
int M;
int repr[180000],key[180000],gid[180000],ng=0;
int nt=0;
vector<vector<int>> perm;
vector<vector<int>> group;
vector<int> lead;
vector<int> gsize;
int one,two,mixed;
// The last block is the complement of the first five.
uint64_t val(const Row&a){
    uint64_t v=0;for(int i=0;i<5;i++)v=(v<<12)|a[i];
    return v;
}
void prepare(int id){
 initmega();
 rows[0]=as.at(id);
 assert((id==0||id==7||id==1) && six.size()==1323652);
 assert(kind(rows[0])==(id==7?2:(id==1?1:0)));
 auto G=symmetry(rows[0]);
 map<Row,int> touched;
 for(auto p:pool)if(kind(p)>=1&&connected(rows[0],p)&&ns(p)<=(id?2:3)){
    touched[p]=0;
 }
 for(int k=0;k<=3;k++){
  for(auto &[p,r]:touched)if((kind(p)==1?0:(kind(p)==2?1:ns(p)))==k&&!r){
    int st=V.size();lead.push_back(st);
    for(int g=0;g<G.size();g++){
      Row z=permute(p,G[g]);int &x=touched.at(z);
      if(x)continue;
      x=V.size()+1;repr[V.size()]=st;gid[V.size()]=ng;key[V.size()]=g;V.push_back(z);
    }
    ng++;gsize.push_back(V.size()-st);
  }
  if(k==0)mixed=V.size(); if(k==1)one=V.size();
  if(k==2)two=V.size();
 }
 M=V.size();
 unordered_map<uint64_t,int> mp;
 for(int i=0;i<M;i++)mp.emplace(val(V[i]),i);
 assert(mp.size()==M);
 for(auto &a:G){
    vector<int> u(M),r(M);
    for(int j=0;j<M;j++){
       int k=mp.at(val(permute(V[j],a)));
       u[j]=k;r[k]=j;
    }
    group.push_back(u);perm.push_back(r);
 }
 cout<<"built "<<V.size()<<" B "<<mixed<<" one "<<one<<" two "<<two<<" leads "<<gid[one-1]+1<<" group "<<G.size()<<" time "<<cputime()<<endl;
}
// Test triples with the fixed matching and any single-singleton row.
// Orbits are contiguous in V; for each representative i suffice j>i.
// Cache all images, including reversed pairs when both are among the
// single-singleton rows (only these are queried as the first index).
struct Table {
  int n,w;
  vector<vector<Bits>> edges;
  vector<Bits> empty;
  long long tests=0,pass=0;
  Table(int m){
    n=m;w=(m+63)/64;empty.resize(w);
    vector<vector<Bits>> tmp(4096,empty);
    edges.resize(one,empty);
    for(int j=0;j<n;j++){
       Mask a[32]={};for(int k=1;k<32;k++){
         auto mask=a[k]=a[k&(k-1)]|V[j][1+__builtin_ctz(k)];
         tmp[mask][j/64]|=1ull<<(j%64);
       }
    }
    for(auto i:lead){
       if(i>=one)break;
       vector<Bits> ban(w);
       Mask a[32]={};for(int k=1;k<32;k++){
         auto mask=a[k]=a[k&(k-1)]|V[i][1+__builtin_ctz(k)];
         for(int y=0;y<w;y++)ban[y]|=tmp[mask][y];
       }
       rows[1]=V[i];
       for(int a=0;a<w;a++)for(Bits f=~ban[a];f;f&=f-1){
         int j=64*a+__builtin_ctzll(f);if(j>=n||j<=i)continue;
         rows[2]=V[j];
         tests++;
         if(test.unique(rows,3)){
            pass++;
            for(int g=0;g<group.size();g++){
               int x=group[g][i],y=group[g][j];
               edges[x][y/64]|=1ull<<(y%64);
               if(y<one)edges[y][x/64]|=1ull<<(x%64);
            }
         }
       }
    }
    cout<<"e "<<tests<<" p "<<pass<<" time "<<cputime()<<endl;
  }
};
