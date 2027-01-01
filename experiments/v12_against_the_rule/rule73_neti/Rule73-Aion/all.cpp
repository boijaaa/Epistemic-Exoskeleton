#include <cstdint>
#include <algorithm>
#include <vector>
#include <cstdio>
#include <cassert>
using namespace std;
using U=uint64_t;
// Bit 0 is the nearest inner bit. Odd-depth black cells require
// all their known neighbors to be black (odd_cells).
constexpr U ALT=0x5555555555555555ULL;
bool valid(U w,int d){
 U k=(1ULL<<(d-1))-1;
 return !((w ^ (w>>1)) & ((w & ALT) | ((w>>1) & ~ALT)) & k);
}
// w has d+3 bits. Right padding comes from W_big; 7 steps discard 14.
U transit(U w, int d){
 U x=(w<<11)|0b10000000101;
 for(int i=0;i<7;i++){
   U a=x>>2,b=x>>1,c=x;
   x=~(a|b|c)|(b&(a^c));
 }
 return x&((1ULL<<d)-1);
}
// Directly evolve the single seed for m=0,...,4.
// Bit 64 is the origin; increasing indices go left. The exterior alternates.
U init(int d,int m){
 using V=__uint128_t;V x=V(1)<<64;
 for(int t=0;t<7*m+3;t++) {
   V a=x>>1,b=x,c=x<<1;
   x=~(a|b|c)|(b&(a^c));
   V mask=((V(1)<<(2*t+3))-1)<<(63-t); x=(x&mask)|((t&1)?V(0):~mask);
 }
 return (x>>(64-(4*m-5)))&((1ULL<<d)-1);
}
int main(){
 // Before m=4 the fixed right padding need not be the true word.
 // Verify the actual 4 transitions with that substitution. This also works
 // for wider windows because the extra outputs do not use the padding.
 for(int m=0;m<4;m++)assert(transit(init(49,m),46)==init(46,m+1));
 // G_d is the set of W_d reachable from the 5 early states, under all
 // allowed 3-bit left completions. Projection sends G_d edges to G_(d-2)
 // edges. Thus a two-bit extension of G_(d-2) contains all of G_d.
 vector<U> w={0};
 for(int d=2;d<=46;d+=2){
 vector<U> next;
 for (int i=0;i<4;i++)for(U v:w){U s=(U(i)<<(d-2))|v;if(valid(s,d))next.push_back(s);}
 w.swap(next);
 vector<bool> seen(w.size(),false);vector<int> q;
 auto index=[&](U s){auto i=lower_bound(w.begin(),w.end(),s)-w.begin();assert(i<(int)w.size() && w[i]==s);return (int)i;};
 auto add=[&](int i){if(!seen[i]){seen[i]=true;q.push_back(i);}};
 for(int m=0;m<=4;m++)add(index(init(d,m)));
 for(int k=0;k<(int)q.size();k++){
   for(U i=0;i<8;i++){ U b=w[q[k]]|(i<<d);if(valid(b,d+3))add(index(transit(b,d))); }
 }
 int n=0;for(int i=0;i<(int)w.size();i++)if(seen[i])w[n++]=w[i];w.resize(n);
 vector<vector<int>> edge(n);
 for(int j=0;j<n;j++)for(U i=0;i<8;i++){ U b=w[j]|(i<<d);if(valid(b,d+3))edge[j].push_back(index(transit(b,d))); }
 // At horizon h, c[i] is unique for all h-edge paths from vertex i.
 // Stop at the first horizon h+1 where two outgoing choices conflict.
 vector<int> c(n),b(n);for(int i=0;i<n;i++)c[i]=w[i]&1;
 int h=0;for(;;h++){
 bool stop=false;
 for(int i=0;i<n;i++){b[i]=c[edge[i][0]];for(int j:edge[i])if(c[j]!=b[i]){stop=true;break;}if(stop)break;}
 if(stop)break;
 c.swap(b); assert(h<200);
 }
 if(d==46) assert(n==3507308 && h==31);
 // width, reachable vertices, guaranteed horizon, depth gain vs 3h
 printf("%d %d %d %d\n",d,n,h,3*h-d);fflush(stdout);
 }
}
