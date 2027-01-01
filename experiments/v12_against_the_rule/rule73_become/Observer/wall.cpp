// Wall check. GCC/Clang, little-endian, 64-bit machine.
// Input is the file generated with ./seed 5501750.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using V=__uint128_t;
constexpr int N=5501750,D=111;
V mask(int d){assert(d>=0 && d<128); return (V(1)<<d)-1;}
int highest(V v){assert(v);return U(v>>64)?127-__builtin_clzll(U(v>>64)):63-__builtin_clzll(U(v));}
int lowest(V v){assert(v);return U(v)?__builtin_ctzll(U(v)):64+__builtin_ctzll(U(v>>64));}
const int g[]={2,2,2,1,1,1,0};
int loss(int h,int l){
 auto b=[&](int j){int r=g[h]+j;
   return ("111010100000"[((50+3*h-r)%12+12)%12]-'0')^(j==0);};
 int j=l;while(b(j)==b(j-l))j++;
 assert(j<=l+12);return j+g[h];
}
vector<V> table(const vector<V>&x,int h){
 vector<V> a(N);
 for(int i=4;i<N;i++){
   V z=(x[i]<<17)|0b10000000101011100;
   for(int k=0;k<h;k++)z=~(z|(z>>1)|(z>>2))|((z>>1)&(z^(z>>2)));
   a[i]=(z>>(17-2*h))&mask(D);
 }
 vector<V> full(a.begin()+4,a.end());sort(full.begin(),full.end());
 auto cnt=full.end()-unique(full.begin(),full.end());
 cout<<"phase "<<h<<" duplicate rows "<<cnt<<endl;assert(!cnt);
 return a;
}
V starts(V x,int l,int w){
 if(w>=D)return 0;
 assert(w>l);
 V z=~(x^(x>>l))&mask(D-l);int r=w-l;
 for(int b=1;b<r&&z;b*=2)z&=z>>min(b,r-b);
 return z;
}
long long scan(const vector<V>&a,int h,int n){
 long long survivors=0;
 for(int l=4;(n-2)*l-14<D;l+=2){
   int w=l*(n-1)-loss(h,l);
   if(w>=D)continue;
   vector<pair<V,int>> cand;
   for(int i=4;i<N;i++){
     V v=starts(a[i],l,w);
     if(!v) continue;
     int d=w;
     if(!(v&1)){
       int full=l*(n-1);
       V t=starts(a[i],l,full);if(!t)continue;
       d=lowest(t)+full;
     }
     if(d<D)cand.emplace_back((V(1)<<d)|(a[i]&mask(d)),i);
   }
   sort(cand.begin(),cand.end());
   long long nb=0,alive=0;
   for(int v=0,e=0;v<(int)cand.size();v=e){
     e=v+1;while(e<(int)cand.size()&&cand[v].first==cand[e].first)e++;
     if(e-v<2)continue;
     int d=highest(cand[v].first);
     for(int j=v+1;j<e;j++){
       int b=cand[j].second;
       for(int i=j-1;i>=v;i--){
         int q=b-cand[i].second;if(n*q>b+1)break;
         if(q%4)continue;nb++;
         int s=n-2;
         for(;s>=2;s--){
           int u=d-(n-1-s)*l;
           if(u<=0){s=1;break;}
           if((a[b-(n-s)*q]^a[b])&mask(u))break;
         }
         if(s<2){
           // The suffix just before the repetitions aligns after a shift by l.
           int c=lowest(a[b]^a[b-q]);
           bool ok=false;
           for(int e=d;e<=c&&!ok;e++){
             ok=true;
             for(int stage=n-1;stage>=2;stage--){
               int pos=e-(n-1-stage)*l;
               int lo=max(0,pos), hi=min(D-l,pos+4*stage);
               if(hi<=lo)continue;
               int i0=b-(n-stage)*q;
               if(((a[i0]^(a[i0+q]>>l))>>lo)&mask(hi-lo)){
                 ok=false;break;
               }
             }
           }
           if(!ok)continue;
           alive++; if(alive<=2)cout<<"  possible b,q,l,d "<<b<<" "<<q<<" "<<l<<" "<<d<<endl;}
       }
     }
   }
   if(cand.size())cout<<" n "<<n<<" l "<<l<<" w "<<w<<" rows "<<cand.size()<<" pairs "<<nb<<" remaining "<<alive<<endl;
   survivors+=alive;
 }
 return survivors;
}
int main(int argc,char**argv){
 assert(argc>=3);
 ifstream f(argv[1],ios::binary);assert(f);
 vector<V> x(N);
 for(V&v:x){U b[8];f.read((char*)b,64);assert(f);v=(V(b[1])<<64)|b[0];}
 vector<long long> total(argc);
 for(int h=0;h<7;h++){
   auto a=table(x,h);
   for(int i=2;i<argc;i++){
     int n=atoi(argv[i]);assert(n>=6&&n<=100);
     total[i]+=scan(a,h,n);
   }
 }
 for(int i=2;i<argc;i++)cout<<"total n "<<argv[i]<<" survivors "<<total[i]<<endl;
}
