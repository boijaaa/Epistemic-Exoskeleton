#include "../closure/core12.h"
struct Stat{long long attempts=0,passed=0,six=0,edges=0,tri=0,ok=0;} s;
void solve(const Multi<4>&A){
 copy(A.begin(),A.end(),P.begin());
 sort(P.begin(),P.begin()+4,[](auto&a,auto&b){return n1(a)<n1(b);});
 vector<Row> cs,Z;
 pool.compatible(P,4,cs);
 s.attempts+=cs.size();
 for(auto &r:cs) if(good(4,r))Z.push_back(r);
 s.passed+=Z.size();
 int n=Z.size(),w=(n+63)/64;
 vector<B> ban(2048*w),adj(n*w);
 for(int i=0;i<n;i++){
   int codes[32]={};
   for(int j=1;j<6;j++)for(int k=0;k<(1<<(j-1));k++){
    int code=codes[k]|(Z[i][j]>>1);codes[k+(1<<(j-1))]=code;
    ban[code*w+(i>>6)]|=1ULL<<(i&63);
   }
 }
 vector<B> can(w);
 for(int i=0;i<n;i++){
    int codes[32]={};
    fill(can.begin(),can.end(),~0ULL);
    for(int j=1;j<6;j++)for(int k=0;k<(1<<(j-1));k++){
     int code=codes[k]|(Z[i][j]>>1);codes[k+(1<<(j-1))]=code;
     for(int l=0;l<=i/64;l++)can[l]&=~ban[code*w+l];
    }
    can[i/64]&=(1ULL<<(i&63))-1;
    P[4]=Z[i];
    for(int a=0;a<=i/64;a++)for(B v=can[a];v;v&=v-1){
       int j=a*64+__builtin_ctzll(v);
       P[5]=Z[j];s.six++;
       if(!t.unique(P,6))continue;
       s.edges++;adj[i*w+a]|=1ull<<(j%64);
       for(int c=0;c<=a;c++)for(B u=adj[j*w+c]&adj[i*w+c];u;u&=u-1){
         int k=c*64+__builtin_ctzll(u);s.tri++;
         P[6]=Z[k];if(!t.unique(P,7))continue;
         s.ok++;Multi<7>T;copy_n(P.begin(),7,T.begin());push(T);
       }
    }
 }
}
int main(int argc,char**argv){
 if(argc<4)return 1;
 int type=atoi(argv[1]),mod=atoi(argv[2]),res=atoi(argv[3]);
 set<Multi<4>> sets;
 int e,n=0;
 while(readable(e)){
  Multi<7> H;copy_n(P.begin(),7,H.begin());done.insert(canonize(H));
  if(count_if(H.begin(),H.end(),[](auto&r){return n1(r)==0;})!=3)continue;
  for(int mask=0;mask<128;mask++)if(__builtin_popcount(mask)==4){
   Multi<4>A;int m=0,pm=0;
   for(int j=0;j<7;j++)if(mask>>j&1){A[m++]=H[j];pm+=n1(H[j])==0;}
   if(pm==type)sets.insert(canonize(A));
  }
 }
 int old=done.size();cerr<<"sets "<<sets.size()<<" old "<<old<<endl;
 pool.init(6);
 auto report=[&](){cerr<<"step "<<n<<" new "<<done.size()-old<<" raw "<<s.attempts<<" pass "<<s.passed<<" six "<<s.six<<" edges "<<s.edges<<" tri "<<s.tri<<" ok "<<s.ok<<" time "<<clock()/1e6<<endl;};
 int a=0;
 for(auto &A:sets){
   if(a++%mod!=res)continue;
   solve(A);n++;
   if(n<10||n%10==0)report();
 }
 cerr<<"done ";report();
}
