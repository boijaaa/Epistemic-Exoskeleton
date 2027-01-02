// Exhaustive test for one restricted 12-position, 10-row family.
// Build: g++ -std=c++17 -O3 -march=native five_shifts_walk.cpp -o five_shifts_walk
// Run: ./five_shifts_walk  (or pass the two arguments 2 0 and 2 1 in separate runs)
// Row partition enumeration and exact cover adapted from
// boijaaa/Epistemic-Exoskeleton, experiments/v15_general_multipliers/times_10/core12.cpp.
// The five required rows each have 6 blocks. Put A_j=2j-1 (1..6),
// B_i=2i (1..5). For each d in {0,1,-1,2,-2}, the corresponding row
// contains every pair B_i,A_{i+d} in range. Other blocks are arbitrary.
// The remaining two 6-block rows are unrestricted. Also include one seed with
// zero perfect matchings and one with a single perfect matching. Starting from
// every such seven-row system with unique naming, replace one row at a time
// by any 6-block partition, maintaining uniqueness. No bound on steps.
// Try every possible triple of additional 5-block rows at every reached node.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using B=uint64_t;
using M=uint16_t;
using Row=array<M,6>;
using Sys=array<Row,10>;
string sr(Row r){string s;for(auto p:r) {for(int j=0;j<12;j++) if(p>>j&1)s+="0123456789AB"[j];s+=" ";}return s;}
void show(const Sys& P,int d=10){for(int i=0;i<d;i++)cout<<sr(P[i])<<endl;cout<<endl;}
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
// Fix names of blocks containing a selected anchor. Assign other blocks to
// distinct names at each position, forcing a sole option whenever possible.
struct State {
    B avail[11],rem;
    M need[11];
};
struct Test {
    int m,owner[64];
    M group[64];
    B contain[12],conflict[64],own[11];

    long long nodes=0;
    void choose(State& s,int y,B q,int i) const{
       s.rem^=q;
       s.need[y]^=group[i];
       for(int c=0;c<m;c++)s.avail[c]&=~q;
       s.avail[y]&=~conflict[i];
    }
    bool alternative(State &s,bool moved) {
      while(s.rem){
        nodes++;
        B seen=0,many=0;
        for(int c=0;c<m;c++){
            many|=seen&s.avail[c];seen|=s.avail[c];
        }
        if(seen!=s.rem)return false;
        if(many!=seen){
           B only=seen^many,q=only&-only;
           int y=0;while(!(s.avail[y]&q))y++;
           int i=__builtin_ctzll(q);
           choose(s,y,q,i);moved|=owner[i]!=y;continue;
        }
        int least=100,y=-1;
        B choices=0;
        for(int c=0;c<m && least>1;c++) {
            for(M p=s.need[c];p;p&=p-1) {
                B v=s.avail[c]&contain[__builtin_ctz(p)];
                int d=__builtin_popcountll(v);
                if(d==0) return false;
                if(d<least) {
                    least=d; choices=v; y=c;
                    if(d==1) break;
                }
            }
        }
        if(y<0) return false;
        B expected=choices&own[y],other=choices^expected;
        while(other|expected) {
            B q=other?(other&-other):expected;
            other&=~q; expected&=~q;
            int i=__builtin_ctzll(q);
            if(!(other|expected)){choose(s,y,q,i);moved|=owner[i]!=y;break;}
            State t=s;
            choose(t,y,q,i);
            if(alternative(t,moved||owner[i]!=y)) return true;
        }
      }
      return moved;
    }
    bool unique(const Sys &R,int count) {
        Sys rows;
        int costs[12]={};
        for(int i=0;i<count;i++)for(M g:R[i]){
            int d=__builtin_popcount(g);
            for(int v=g;v;v&=v-1)costs[__builtin_ctz(v)]+=d*d;
        }
        int best=max_element(costs,costs+12)-costs;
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
                owner[n]=i;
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
        return !alternative(s,false);
    }
};


// Restricted-growth partition enumeration.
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

// A pair fails if some nonempty union of blocks avoiding 0 is a
// union in both rows. Index these forbidden intersections by bit masks.
struct Pool{
 int h,count,N;
 vector<Row> rows;
 vector<B> ban;
 void init(int shape){
  h=shape; Row tmp={}; enumerate(0,0,h,tmp,rows);count=rows.size();N=(count+63)/64;
  ban.assign(N*2048,0);
  for(int i=0;i<count;i++){
   auto &r=rows[i];
   int codes[64]={};
   for(int j=1;j<h;j++)for(int k=0;k<(1<<(j-1));k++){
    int code=codes[k]|(r[j]>>1);codes[k+(1<<(j-1))]=code;
    ban[code*N+(i>>6)]|=1ULL<<(i&63);
   }
  }
 }
 int compatible(const Sys&P,int m,vector<Row>&out){
  vector<B>A(N,~0ULL);if(count&63)A.back()=(1ULL<<(count&63))-1;
  for(int i=0;i<m;i++){
   auto &r=P[i];
   int codes[64]={};
   for(int j=1;j<6&&r[j];j++)for(int k=0;k<(1<<(j-1));k++){
    int code=codes[k]|(r[j]>>1);codes[k+(1<<(j-1))]=code;
    B *src=ban.data()+code*N;
    for(int z=0;z<N;z++)A[z]&=~src[z];
   }
  }
  out.clear();for(int t=0;t<N;t++)for(B x=A[t];x;x&=x-1)out.push_back(rows[t*64+__builtin_ctzll(x)]);return out.size();
 }
} pool;
Test t;
Pool light;
Sys P;
bool good(int d,Row r){
 for(int i=0;i<d;i++)if(!connected(P[i],r))return false;
 Sys H;int n=0;
 for(int i=0;i<d;i++){
  H[n++]=P[i];
  if(n>=4){
   H[n]=r;if(!t.unique(H,n+1))return false;
  }
 }
 P[d]=r;return true;
}

using Prefix=array<Row,5>;
map<Prefix,vector<pair<Row,Row>>> batch;
vector<Row> candidate[5];
int five_count=0, core_count=0;
void build_prefix(int d){
 if(d<5){
  for(auto &r:candidate[d])if(good(d,r) && (d>=4||t.unique(P,d+1)))build_prefix(d+1);
  return;
 }
 five_count++;
 Prefix k;
 copy(P.begin(),P.begin()+5,k.begin());
 vector<Row> cs,z;
 pool.compatible(P,5,cs);
 for(auto &r:cs)if(good(5,r))z.push_back(r);
 for(int i=0;i<int(z.size());i++){
   P[5]=z[i];
   for(int j=0;j<i;j++)if(connected(z[i],z[j])){
     P[6]=z[j];
     if(t.unique(P,7)){
       batch[k].push_back({P[5],P[6]});
       core_count++;
     }
   }
 }
}
// Group positions by permutation-invariant signatures, then try every
// permutation within each tied class. No pruning depends on hash equality.
// The two sets below store complete normalized arrays, never hashes.
template<size_t D>using Multi=array<Row,D>;
using U=uint64_t;
U stir(U x) {x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
template<size_t D> Multi<D> canonize(Multi<D> R){
 array<U,12> colors;colors.fill(0);
 for(int it=0;it<5;it++){
   array<U,12>N{};bool unique=true;
   for(auto &r:R){
    U w[6]={},h=0;
    for(int j=0;j<6;j++){
     for(int x=r[j];x;x&=x-1)w[j]+=stir(colors[__builtin_ctz(x)]);
     h+=stir(w[j]);
    }
    for(int j=0;j<6;j++)for(int x=r[j];x;x&=x-1)N[__builtin_ctz(x)]+=stir(w[j]^stir(h));
   }
   for(int i=0;i<12;i++){
     colors[i]=stir(colors[i])^N[i];
     for(int j=0;j<i;j++)if(colors[i]==colors[j])unique=false;
   }
   if(unique)break;
 }
 array<int,12> p; iota(p.begin(),p.end(),0);
 sort(p.begin(),p.end(),[&](int a,int b){return colors[a]<colors[b];});
 Multi<D> best{};best[0][0]=65535;
 auto go=[&](auto &&self,int i)->void{
   if(i==12){
    Multi<D> Q{};
    int map[12];for(int j=0;j<12;j++)map[p[j]]=1<<j;
    for(int j=0;j<D;j++){
     for(int k=0;k<6;k++)for(M x=R[j][k];x;x&=x-1)Q[j][k]|=map[__builtin_ctz(x)];
     sort(Q[j].begin(),Q[j].end());for(auto &b:Q[j])if(b&1){swap(b,Q[j][0]);break;}
    }
    sort(Q.begin(),Q.end());best=min(best,Q);return;
   }
   int j=i+1;
   while(j<12&&colors[p[j]]==colors[p[i]])j++;
   sort(p.begin()+i,p.begin()+j);
   do{self(self,j);}while(next_permutation(p.begin()+i,p.begin()+j));
 };
 go(go,0);return best;
}
set<Multi<7>> done;
set<Multi<6>> stairs;
vector<Multi<7>> queue7;
void push(const Multi<7>&R){
 Multi<7> H=canonize(R);
 if(done.insert(H).second){
  queue7.push_back(H);

 }
}
int n1(const Row&r){int n=0;for(M x:r)n+=__builtin_popcount(x)==1;return n;}
static long long vertices=0,edges=0,triangles=0;
bool run(int id){

 if(!t.unique(P,7))throw runtime_error("not unique");
 vector<Row>cand,z;light.compatible(P,7,cand);
 sort(P.begin(),P.begin()+7,[](Row a,Row b){return n1(a)<n1(b);});
 Sys base=P;
 swap(base[2],base[6]);swap(base[3],base[5]);
 for(auto &r:cand){
    Sys H{};H[0]=r;
    for(int j=0;j<7;j++)H[j+1]=base[j];
    if(!t.unique(H,5))continue;
    swap(H[3],H[6]);swap(H[4],H[7]);
    if(!t.unique(H,5)||!t.unique(H,6))continue;
    swap(H[3],H[6]);swap(H[4],H[7]);
    if(!t.unique(H,6)||!t.unique(H,7)||!t.unique(H,8))continue;
    z.push_back(r);
 }
 int e=0,tri=0,cr=0;
 vector<vector<int>>v(z.size());
 for(int j=0;j<z.size();j++){
  P[7]=z[j];
  for(int k=0;k<j;k++)if(connected(z[j],z[k])){
   cr++;P[8]=z[k];
   if(!t.unique(P,9))continue;
   e++;
   for(int l:v[k])if(binary_search(v[j].begin(),v[j].end(),l)){
    tri++;P[9]=z[l];if(t.unique(P,10)){cout<<"FOUND"<<endl;show(P);return true;}
   }
   v[j].push_back(k);
  }
 }
 // See whether all admissible extra rows contain one of two specific blocks.
 int x=0,y=0;
 if(!z.empty())for(M b:z[0])if(b){
    int k=0;while(k<z.size()&&find(z[k].begin(),z[k].end(),b)!=z[k].end())k++;
    if(k==z.size()){x=b;y=b;break;}
    for(M c:z[k])if(c){
       bool cover=true;for(auto&r:z)if(find(r.begin(),r.end(),b)==r.end()&&find(r.begin(),r.end(),c)==r.end()){cover=false;break;}
       if(cover){x=b;y=c;break;}
    }
    if(x)break;
 }
 
 int minor=-1;
 if(!z.empty()){
   int n=0;for(auto &r:z)n+=connected(z[0],r);
   bool complete=(n*(z.size()-n)==e);
   for(int j=0;j<z.size()&&complete;j++)for(int k=0;k<j;k++)
     if(connected(z[j],z[k])!=(connected(z[j],z[0])!=connected(z[k],z[0])))complete=false;
   if(complete)minor=min(n,int(z.size())-n);
 }
 cerr<<"code "<<id<<" pair "<<x<<" "<<y<<" minor "<<minor<<endl;
 vertices+=z.size();edges+=e;triangles+=tri;
 cerr<<"Core "<<id<<" c "<<cand.size()<<" v "<<z.size()<<" cr "<<cr<<" e "<<e<<" tri "<<tri<<" t "<<clock()/1e6<<endl;
 return false;
}
int main(int argc,char**argv){
 if(argc!=1 && (argc!=3||stoi(argv[1])<=0||stoi(argv[2])<0||stoi(argv[2])>=stoi(argv[1])))
   throw invalid_argument("supply two integers, total and index");
 int checked=0;

 pool.init(6);
 int ds[]={0,1,-1,2,-2};
 for(auto&r:pool.rows)for(int d=0;d<5;d++){
   bool ok=true;
   for(int i=1;i<=5;i++){
      int j=i+ds[d];
      if(j<1||j>6)continue;
      M g=(1<<(2*i))|(1<<(2*j-1));
      if(find(r.begin(),r.end(),g)==r.end()){ok=false;break;}
   }
   if(ok)candidate[d].push_back(r);
 }
 build_prefix(0);
 cerr<<"prefixes "<<five_count<<" cores "<<core_count<<" batches "<<batch.size()<<endl;
 if(five_count!=57 || core_count!=273)throw runtime_error("unexpected core count");

 for(auto &item:batch){
   for(auto& pair:item.second){
     Multi<7> seed;
     copy(item.first.begin(),item.first.end(),seed.begin());
     seed[5]=pair.first;seed[6]=pair.second;push(seed);
   }
 }
 size_t original=queue7.size();
 // Also investigate two explicit seeds with fewer perfect matchings.
 for(auto &seed:{Multi<7>{{
  {3073,512,384,68,48,10},
  {2051,1024,768,192,40,20},
  {1,2568,1152,260,96,18},
  {35,3072,576,256,144,12},
  {9,2576,1028,288,128,66},
  {549,2048,1282,136,64,16},
  {89,2176,1536,258,32,4}
}},
Multi<7>{{
  {3,2052,1536,320,160,24},
  {2053,1280,512,192,48,10},
  {17,3074,576,288,136,4},
  {13,2560,1152,256,80,34},
  {129,2128,1024,544,264,6},
  {769,2048,1040,128,108,2},
  {257,3584,150,64,32,8}
}}}){
   for(auto &r:seed){
     M union_mask=0;
     for(M g:r){
       if(!g||(union_mask&g))throw runtime_error("overlapping seed");
       union_mask|=g;
     }
     if(union_mask!=4095)throw runtime_error("incomplete seed");
   }
   copy(seed.begin(),seed.end(),P.begin());
   if(!t.unique(P,7))throw runtime_error("invalid seed");
   push(seed);
 }
 // Each six-row subsystem is extended exactly once, trying all 1,323,652
 // six-block partitions with the bit-mask prefilter. Only identical normalized
 // arrays are deduplicated. The growing queue is exhausted before testing triples.
 for(int idx=0;idx<queue7.size();idx++){
  Multi<7> X=queue7[idx];
  for(int drop=0;drop<7;drop++){
    int w=0;Multi<6> H;
    for(int j=0;j<7;j++)if(j!=drop){H[w++]=X[j];}
    H=canonize(H);
    if(!stairs.insert(H).second) continue;
    sort(H.begin(),H.end(),[](const Row&a,const Row&b){return n1(a)<n1(b);});
    copy(H.begin(),H.end(),P.begin());vector<Row>cs;pool.compatible(P,6,cs);
    for(auto &r:cs){
     if(good(6,r)){
      Multi<7>K;copy_n(P.begin(),7,K.begin());push(K);
     }
    }
  }

 }
 pool=Pool{};
 array<int,4> counts{};
 for(auto &H:queue7){
   int p=0;for(auto&r:H)p+=!n1(r);
   if(p>3)throw runtime_error("four perfect matchings");
   counts[p]++;
 }
 cout<<"initial "<<original<<" plus two seeds; six-row subsets "<<stairs.size()
     <<"; closure "<<queue7.size()<<"; perfect-matching histogram";
 for(auto &x:counts)cout<<" "<<x;
 cout<<endl;
#ifdef ONLY_CLOSURE
 return 0;
#endif
 light.init(5);
 for(int i=0;i<int(queue7.size());i++){
   if(argc>1&&i%stoi(argv[1])!=stoi(argv[2]))continue;
   copy(queue7[i].begin(),queue7[i].end(),P.begin());
   if(run(i))throw runtime_error("complete system found");
   checked++;
 }
 cout<<"checked "<<checked<<" vertices "<<vertices<<" edges "<<edges<<" triangles "<<triangles<<endl;
 return 0;
}
