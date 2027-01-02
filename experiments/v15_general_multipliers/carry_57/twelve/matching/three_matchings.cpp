// Base 12, multiplier 10. Enumerate all unique seven-row families
// containing three perfect matchings. Test extension by three 5-block rows.
// Group masks use bits 0,...,11. Based on the partition and exact-cover
// routines from boijaaa/Epistemic-Exoskeleton, times_10/core12.cpp.
// g++ -O3 -march=native -std=c++17 three_matchings.cpp -o three_matchings
// Run once for each integer 0..6: e.g. ./three_matchings 0
#include <cassert>
#include <fstream>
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
constexpr Row left_cycle={2049,6,24,96,384,1536};
constexpr Row right_cycle={3,12,48,192,768,3072};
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

            for(int c=0;c<m;c++) {
                t.avail[c]&=~q;
                if(c==y) t.avail[c]&=~conflict[i];

            }
            
            t.need[y]^=group[i];
            if(alternative(t,moved||owner[i]!=y)) return true;
        }
        return false;
    }
    // Choose a high-incidence anchor. Reordering the blocks in each row
    // fixes the block containing this anchor to the original row label.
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
Row canon(Row p) {
    Row best={5000};
    for(int i=0;i<12;i++) for(int d=1;d<=23;d+=22) {
        Row q={};
        for(int k=0;k<6;k++) for(int j=0;j<12;j++) if(p[k]>>j&1) q[k]|=1<<((i+d*j)%12);
        for(int j=0;j<6;j++) if(q[j]&1) swap(q[j],q[0]);
        sort(q.begin()+1,q.end()); best=min(best,q);
    }
    return best;
}
using Perm = array<int,12>;
struct Iso{
    Row rep;
    vector<Perm> perm;
};
Row permute(const Row&p,const Perm&a){
    Row q={};
    for(int k=0;k<6;k++)for(auto v=p[k];v;v&=v-1)q[k]|=1<<a[__builtin_ctz(v)];
    for(int k=1;k<6;k++)if(q[k]&1)swap(q[0],q[k]);sort(q.begin()+1,q.end());return q;
}
// A pair of perfect matchings has to be one alternating 12-cycle.
// Each isomorphism comes from a choice of ordered matchings for this
// cycle (six choices), and a starting vertex (twelve choices).
Iso symmetries(Row p){
    array<Row,3> P={left_cycle,right_cycle,p};
    int neighbor[3][12];for(int j=0;j<3;j++)for(auto v:P[j]){
        int x=__builtin_ctz(v),y=__builtin_ctz(v&(v-1));neighbor[j][x]=y;neighbor[j][y]=x;
    }
    Iso iso;iso.rep={5000};
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)for(int x=0;x<12;x++){
        int y=x;Perm map;
        for(int z=0;z<12;z++){map[y]=z;y=neighbor[z%2?j:i][y];}
        Row q=permute(P[3-i-j],map);
        iso.rep=min(iso.rep,q);
        if(p==q) iso.perm.push_back(map);
    }
    return iso;
}
vector<Row>six,five;
vector<Iso> types;
void init(){
 Row tmp{};enumerate(0,0,6,tmp,six);enumerate(0,0,5,tmp,five);
 rows[0]=left_cycle;rows[1]=right_cycle;set<Row> pairs;
 for(auto p:six) if(ns(p)==0&&extend(p,2))pairs.insert(canon(p));
 for(auto p:pairs){auto iso=symmetries(p);if(iso.rep==p)types.push_back(iso);}
}

double cputime(){return double(clock())/CLOCKS_PER_SEC;}

// Specialized exact cover for a pair of 6-block rows together with
// the initial triple. Each row has five unanchored blocks.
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
const int BS=305;
struct MaskSet {
 Bits bits[BS]{};
 void set(int n){bits[n/64]|=1ull<<(n%64);}
 bool get(int n)const{return bits[n/64]>>(n%64)&1;}
};
MaskSet bad[4096];
// Enumerate the four remaining rows. A necessary condition for
// compatibility is that two rows have no common nontrivial union of
// blocks. Keep only unions not containing zero, one from each complementary
// pair. The done table records all forbidden pairs before exact cover.
struct CoreList{
 vector<Row> H;
 vector<MaskSet> done,adj;
 vector<vector<int>> equivalent;
 vector<array<Mask,31>> splits;
 int size,bsize;
 vector<vector<int>> groupidx;
 int id;long long tests5=0,tests6=0,tests7=0,unique5=0,unique6=0,unique7=0;
 const Iso& iso;
 vector<array<Row,4>> found;
 CoreList(int type):id(type),iso(types[type]){
    rows[2]=iso.rep;
    for(auto r:six)if(extend(r,3))H.push_back(r);
    size=H.size();bsize=(size+63)/64;
    sort(H.begin(),H.end(),[](const Row &a,const Row &b){
       if(ns(a)!=ns(b))return ns(a)>ns(b);return a<b;
    });
    cout<<"size "<<size<<endl;assert(bsize<=BS);
    done.resize(size);adj.resize(size);splits.resize(size);groupidx.resize(size);
    map<Row,int> table;
    for(int i=0;i<size;i++)table[H[i]]=i;
    for(int i=0;i<size;i++){
       auto p=H[i];array<Mask,32> mask{};
       for(int v=1;v<32;v++){mask[v]=mask[v&(v-1)]|p[1+__builtin_ctz(v)];splits[i][v-1]=mask[v];bad[mask[v]].set(i);}
       for(auto &a:iso.perm)groupidx[i].push_back(table.at(permute(p,a)));
    }
    for(int i=0;i<size;i++)for(auto v:splits[i]){
       for(int j=0;j<bsize;j++)done[i].bits[j]|=bad[v].bits[j];
    }
 }
 bool pairOK(int i,int j){
    if(!done[i].get(j)){
       rows[3]=H[i];rows[4]=H[j];tests5++;bool b=fast.unique();unique5+=b;
       for(int k=0;k<int(iso.perm.size());k++){
          int x=groupidx[i][k],y=groupidx[j][k];
          done[x].set(y);done[y].set(x);if(b){adj[x].set(y);adj[y].set(x);}
       }
       return b;
    }
    return adj[i].get(j);
 }
 bool triOK(int i,int j,int k){
    rows[3]=H[i];rows[4]=H[j];rows[5]=H[k];tests6++;bool b=test.unique(rows,6);unique6+=b;return b;
 }
 // Every orbit has a representative whose smallest row index is
 // minimal under the triple's automorphisms. The other three rows
 // must form a triangle among its neighbours. For each 4-clique
 // check the full family, with 6-row tests as an early rejection.
 void work(int i){
   if(*min_element(groupidx[i].begin(),groupidx[i].end())!=i)return;
   vector<int>cand;
   for(int j=i+1;j<size;j++)if(pairOK(i,j))cand.push_back(j);
   int n=cand.size();
   vector<vector<int>> edges(n);
   for(int a=0;a<n;a++){
      int j=cand[a];
      for(int b=a+1;b<n;b++){
        int k=cand[b];if(!pairOK(j,k))continue;
        
        for(int c:edges[b])if(binary_search(edges[a].begin(),edges[a].end(),c)){
            int h=cand[c];
            if(!triOK(i,j,k)||!triOK(i,h,k)||!triOK(i,h,j)||!triOK(h,j,k))continue;
            rows[6]=H[i];tests7++;
            if(!test.unique(rows,7))continue;
            unique7++;found.push_back({rows[3],rows[4],rows[5],rows[6]});
        }
        edges[b].push_back(a);
      }
   }
 }
 void report(int i){
   cout<<"i="<<i<<" n="<<unique5<<" "<<unique6<<" "<<unique7<<" checked="<<tests5<<" "<<tests6<<" "<<tests7<<" time "<<cputime()<<endl;
 }
 void run(){
    for(int i=0;i<size;i++){
       work(i);if(i%1000==0)report(i);
    }
    report(size);
 }
};
constexpr int W=4500;
using CandidateSet=array<Bits,W>;
CandidateSet ban[4096];
// A 5-block row must be compatible with all subsets of the fixed
// seven. Test selected subsets before the whole family. For each family
// form the graph of compatible pairs of 5-block rows, and test triangles.
struct LightSearch{
 int w;
 map<Row,vector<unsigned char>> compatibility;
 vector<Row>L;
 map<Row,vector<Bits>> extmap;
 map<Row,int> sizemap;
 set<array<Row,4>> seen;
 const Iso &iso;
 int calls=0; long long vertices=0,totalEdges=0,triangles=0;
 LightSearch(int type):iso(types[type]){
    rows[2]=iso.rep;
    for(auto q:five)if(extend(q,3))L.push_back(q);
    w=(L.size()+63)/64;assert(w<=W);
    for(int i=0;i<int(L.size());i++){
       Mask masks[16]={};
       for(int j=1;j<16;j++){
         Mask k=masks[j]=masks[j&(j-1)]|L[i][1+__builtin_ctz(j)];
         ban[k][i/64]|=1ull<<(i%64);
       }
    }
    cout<<"light candidates "<<L.size()<<" "<<cputime()<<endl;
 }
 vector<Bits> exclusion(const Row &p){
    Mask masks[32]={};vector<Bits> b(w);
    for(int j=1;j<32;j++){
      Mask k=masks[j]=masks[j&(j-1)]|p[1+__builtin_ctz(j)];
      for(int i=0;i<w;i++)b[i]|=ban[k][i];
    }
    return b;
 }
 bool run(array<Row,4> V){
    sort(V.begin(),V.end(),[](Row a,Row b){if(ns(a)!=ns(b))return ns(a)>ns(b);return a<b;});swap(V[0],V[3]);
    array<Row,4> opt=V;sort(opt.begin(),opt.end());
    for(auto &a:iso.perm){
      array<Row,4> q;for(int j=0;j<4;j++)q[j]=permute(V[j],a);sort(q.begin(),q.end());opt=min(q,opt);
    }
    if(!seen.insert(opt).second)return false;
    for(int j=0;j<4;j++)rows[j+3]=V[j];assert(test.unique(rows,7));
    vector<Bits> b(w);
    for(auto &p:V){
      auto x=exclusion(p);for(int i=0;i<w;i++)b[i]|=x[i];
    }
    if(L.size()%64)b[w-1]|=(~Bits(0))<<(L.size()%64);
    unsigned char* lookup[4];
    for(int j=0;j<4;j++){
      auto &data=compatibility[V[j]];if(data.empty())data.resize(L.size());
      lookup[j]=data.data();
    }
    int cnt=0,c6=0,c7=0;
    vector<Row> ok;
    for(int i=0;i<w;i++)for(Bits z=~b[i];z;z&=z-1){
        int l=64*i+__builtin_ctzll(z); Row q=L[l];
        cnt++;
        bool accept=true;
        rows[4]=q;
        for(int j=0;j<4&&accept;j++){
          unsigned char &state=lookup[j][l];
          if(!state){rows[3]=V[j];state=test.unique(rows,5)?1:2;}
          if(state==2)accept=false;
        }
        if(!accept)continue;
        rows[3]=V[0];rows[4]=V[1];
        rows[5]=q;if(!test.unique(rows,6))continue;c6++;
        rows[3]=V[2];rows[4]=V[3];
        if(!test.unique(rows,6))continue;
        rows[3]=V[0];rows[4]=V[1];
        rows[5]=V[2];rows[6]=q;if(!test.unique(rows,7))continue;c7++;
        rows[6]=V[3];rows[7]=q;if(!test.unique(rows,8))continue;
        ok.push_back(q);
    }
    for(int j=0;j<4;j++)rows[j+3]=V[j];
    int n=ok.size();vector<vector<int>> neighbors(n);int edges=0,tris=0;
    for(int i=0;i<n;i++){
        rows[7]=ok[i];
        for(int j=0;j<i;j++)if(extend(ok[j],8)){
           edges++;
           for(int k:neighbors[j])if(binary_search(neighbors[i].begin(),neighbors[i].end(),k)){
              tris++;
              if(extend(ok[k],9)){
                cout<<"WIN"<<endl;
                for(auto &row:rows){for(auto v:row)cout<<v<<" ";cout<<ps(row)<<endl;}
                throw runtime_error("Unique ten-row family found");
              }
           }
           neighbors[i].push_back(j);
        }
    }
    vertices+=n;totalEdges+=edges;triangles+=tris;
    cout<<"id "<<++calls<<" inputs "<<cnt<<" c6 "<<c6<<" c7 "<<c7<<" c8 "<<n<<" edges "<<edges<<" tri "<<tris<<" time "<<cputime()<<endl;
    return false;
 }
};
#ifndef THREE_MATCHINGS_LIBRARY
int main(int argc,char**argv){
    if(argc!=2 && argc!=3)throw runtime_error("usage: ./three_matchings type  (type=0,...,6)");
    int id=stoi(argv[1]);
    if(id<0||id>=7)throw runtime_error("invalid type");
    init();
    if(types.size()!=7||six.size()!=1323652||five.size()!=1379400)
        throw runtime_error("partition generation failed");
    for(int i=0;i<7;i++)cout<<i<<" "<<ps(types[i].rep)<<" group "<<types[i].perm.size()<<endl;
    vector<array<Row,4>> allCores;
    {
        CoreList core(id);
        core.run();
        allCores.swap(core.found);
    }
    if(allCores.empty()){
        cout<<"PASS type "<<id<<": no seven-row family"<<endl;
        return 0;
    }
    LightSearch search(id);
    if(argc==3){
        ofstream output(argv[2],ios::binary);
        if(!output)throw runtime_error("cannot create output");
        for(auto &q:allCores)output.write(reinterpret_cast<const char*>(&q),sizeof(q));
        if(!output)throw runtime_error("write failed");
    }
    for(auto &q:allCores)search.run(q);
    cout<<"PASS type "<<id<<" cores "<<search.calls
        <<" vertices "<<search.vertices<<" edges "<<search.totalEdges
        <<" triangles "<<search.triangles<<endl;
}
#endif
