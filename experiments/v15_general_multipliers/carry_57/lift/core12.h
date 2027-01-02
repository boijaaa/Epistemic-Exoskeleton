// Partition enumeration, exact cover and canonicalization adapted from Carry-Lean, twelve/shifts/five_shifts_walk.cpp.
#include <bits/stdc++.h>
using namespace std;
using B=uint64_t;
using M=uint16_t;
using Row=array<M,6>;
using Sys=array<Row,10>;
Sys orig={{
 {21,66,264,1056,512,2176},
 {5,18,72,288,1152,2560},
 {41,132,528,64,256,3074},
 {2049,6,24,96,384,1536},
 {3,12,48,192,768,3072},
 {11,36,144,576,2304,1024},
 {1361,2,8,32,2048,644},
 {683,4,16,1280,2112},
 {85,128,2592,258,1032},
 {427,1088,516,2064}
}};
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
vector<Row> v[7];
using Key=array<B,2>;
int n1(const Row&r){int n=0;for(M x:r)n+=__builtin_popcount(x)==1;return n;}
int pp(const Row&r){int n=0;for(M x:r)n+=__builtin_popcount(x)==2;return n;}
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
bool readable(int &e){
 string s;getline(cin,s);if(!cin)return false;e=s.back()-48;
 for(int i=0;i<7;i++){
  getline(cin,s); P[i]={};stringstream q(s);string b;int j=0;while(q>>b){
   M v=0;for(char c:b)v|=1<<(isdigit(c)?c-'0':c-'A'+10);P[i][j++]=v;
  }
 }
 getline(cin,s);return true;
}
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
set<Multi<5>> stairs;
vector<Multi<7>> queue7;
void push(const Multi<7>&R){
 Multi<7> H=canonize(R);
 if(done.insert(H).second){
  queue7.push_back(H);
  cout<<"#"<<queue7.size()<<endl;for(auto r:H)cout<<sr(r)<<endl;cout<<endl;
 }
}
