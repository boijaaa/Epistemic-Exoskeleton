// Rule 73. An exact finite-graph test for the inner edge of a
// period-three band. Compile with g++ -O3 -std=c++17.
#ifdef NDEBUG
#error Assertions required
#endif
#include <array>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <string>
#include <cassert>
using namespace std;
using u64=uint64_t;
// x: two bits per clock. fire and ask are queues, head in bit 0.
struct State{u64 x,fire,ask;bool operator==(const State&o)const{return x==o.x&&fire==o.fire&&ask==o.ask;}};
struct Hash{size_t operator()(const State &s)const{
 size_t k=s.x*0xb00fcd91651298adULL+s.fire*0x4d5a06ab197772dfULL+s.ask*0xa3c002f17c3554abULL;
 return (k^(k>>23))*0x65086ac29114383dULL;
}};
int b,P;
int v(u64 x,int i){return (x>>(2*i))&3;}
State start(const string&seq){
 b=2*seq.size();assert(b<=30&&P<=63);
 int phase=0;State s{};
 for(int i=0;i<b/2;i++){
  s.x|=u64(5*phase)<<(4*i);
  phase=(phase+(seq[i]=='+'?1:2))%3;
 }
 assert(phase==P%3);
 for(int i=0;i<P;i++)if((P-i)%3==0)s.fire|=u64(1)<<i;
 return s;
}
inline State nextstate(State s,bool l){
 assert(v(s.x,0)==0||!l);
 State n={0,s.fire>>1,s.ask>>1};
 bool f=!v(s.x,0);
 if(f)n.fire|=u64(1)<<(P-1);
 if(l)n.ask|=u64(1)<<(P-1);
 for(int i=0;i<b;i++){
  int c=v(s.x,i);
  bool left=i?!v(s.x,i-1):l;
  bool right=i+1<b?!v(s.x,i+1):(s.fire&1);
  int d=c?c-1:1+(left^right);
  n.x|=u64(d)<<(2*i);
 }
 return n;
}
u64 masks[3][3][512];
// For each possible row of the rightmost three clocks enumerate both
// values of their external left input.  The right input w is encoded
// by 0: no fire, 1: fire and require no answer, 2: fire and require fire.
void initmask(){
 for(int i=0;i<27;i++){
  int l=i%3,m=(i/3)%3,r=i/9;
  for(int w=0;w<3;w++){
   if(w&&((r==0)!=(w==2)))continue;
   for(int a=0;a<2;a++){
    int p=l?l-1:1+(a^(m==0));
    int q=m?m-1:1+((l==0)^(r==0));
    int z=r?r-1:1+((m==0)^(w>0));
    for(int k=0;k<512;k++)if(k&(1<<(i%9)))masks[w][i/9][k]|=u64(1)<<(p+3*q+9*z);
   }
  }
 }
}
// Overapproximation: the final three clocks must be able to satisfy
// the full queue. No actual infinite trajectory can fail this test.
bool legal(State s){
 int c=v(s.x,b-1);
 u64 y= u64(1)<<(v(s.x,b-3)+3*v(s.x,b-2)+9*c);
 for(int i=0;i<P;i++){
  int w=((s.fire>>i)&1)+((s.ask>>i)&1);
  y=masks[w][0][y&511]|masks[w][1][(y>>9)&511]|masks[w][2][y>>18];
  if(!y)return false;
 }
 return true;
}
struct Frame {State s;int n;};
void run(string seq){
 State init=start(seq);
 if(!legal(init)) {cout<<seq<<","<<P<<",0,0,0,0"<<endl;return;}
 // U_0 = 0 forces contact with the clock on the left.  Thereafter
 // permit both choices until their consistency can be checked.
 vector<Frame> stk={{nextstate(init,true),0}};
 unordered_map<State,int,Hash> reg;
 int cycle=0,pre=0;size_t depth=0;
 while(!stk.empty()){
  auto& f=stk.back();auto s=f.s;
  if(!f.n){
   if(!legal(s)){stk.pop_back();continue;}
   auto p=reg.emplace(s,int(stk.size()));
   if(!p.second){
    if(!p.first->second){stk.pop_back();continue;}
    pre=p.first->second;
    cycle=stk.size()-pre;break;
   }
   
   depth=max(depth,stk.size());
  }
  if(f.n>(v(s.x,0)==0)){reg.at(s)=0;stk.pop_back();continue;}
  bool l=(f.n++==1);
  stk.push_back({nextstate(s,l),0});
 }
 cout<<seq<<","<<P<<","<<reg.size()<<","<<depth<<","<<pre<<","<<cycle<<endl;
 assert(cycle==0); if(cycle>0){
  cerr<<seq<<" "<<P<<" "<<pre<<" "<<cycle<<" ";
  for(auto &fr:stk){for(int i=0;i<b;i++)cerr<<v(fr.s.x,i);cerr<<" ";}
  cerr<<endl;
 }
}
int main(){
 initmask(); int lim=55;
 cout<<"signs,period,nodes,depth,entry,cycle"<<endl;
 for(P=8;P<=lim;P++)
  for(int d=1;7*d<P;d++)
   for(int code=1;code<(1<<d);code++){
    int plus=__builtin_popcount(code);
    int k=P-(2*plus-d);
    if(k%3!=0 ||plus==d ||!plus)continue;
    string seq;
    for(int i=0;i<d;i++)seq+=((code>>i)&1)?'+':'-';
    bool canon=true;for(int i=1;i<d;i++)if(seq>seq.substr(i)+seq.substr(0,i))canon=false;
    // By the existing triad lemma a mixed word must contain +-+.
    if(canon && (seq+seq).find("+-+")!=string::npos)run(seq);
   }
}
