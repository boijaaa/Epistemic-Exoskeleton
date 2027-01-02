#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <fstream>
#include <numeric>
#include <random>
#include <chrono>
using namespace std;
// Processing order is LSB first.
template<int b,int m> struct Search {
 static constexpr int R=b*m,S=1024;
 using Tab=array<int,R>;
 using Metrics=array<array<int,b>,R>;
 Tab truth{};

 int visits[R]={},w[S],y[S];
 int k,r,n;
 long long eligible=0, winners=0,calls=0;
 Search(int budget,int extra=0){
    k=budget;r=2*k+1;n=r*R+extra;assert(n<S);
    for(int z=0;z<R;z++)truth[z]=(m*(z%b)+z/b)/b;
 }
 // Row cost equals its size minus the largest output multiplicity.
 static inline int increment(Metrics &counts,int z,int bit){
   int value=++counts[z][bit], most=0;
   for(int j=0;j<b;j++)if(j!=bit)most=max(most,counts[z][j]);
   return value<=most;
 }
 bool reject(const Tab&t,int a=0)const {
   Metrics counts{};int cost=0;
   for(int i=0;i<n;i++){
    int z=a*b+w[i];
    cost+=increment(counts,z,y[i]);
    if(cost>=r)return false;
    a=t[z];
   }
   return true;
 }
 Tab opt{};
 Metrics counts{};
 int expected[S];
 // Canonical labeling in order of first visits. Each newly visited
 // row can point to an old label or to the next unused label. At a leaf,
 // an equivalent machine must follow precisely the same labeled path
 // because the true states are reachable and have distinct behavior.
 // Conversely that same path uses every row at least 2*k+1 times.
 // It cannot change any output while keeping cost below this bound.
 bool alternative(int i,int a,int num,int cost,bool distinct){
   calls++;
   if(i==n)return distinct;
   int z=a*b+w[i];
   cost+=increment(counts,z,y[i]);
   bool problem=false;
   if(cost<r){
    if(opt[z]<0){
      for(int j=0;j<=num&&j<m&&!problem;j++){
       opt[z]=j;problem=alternative(i+1,j,num+(j==num),cost,distinct||j!=expected[i]);
      }
      opt[z]=-1;
    }else{
      problem=alternative(i+1,opt[z],num,cost,distinct||opt[z]!=expected[i]);
    }
   }
   --counts[z][y[i]];
   return problem;
 }
 void reset(){
   int names[m],a=0,next=1;
   fill_n(names,m,-1);names[0]=0;
   fill_n(visits,R,0);
   for(int i=0;i<n;i++){
    int z=b*a+w[i];
    visits[z]++;
    y[i]=(a+m*w[i])%b;
    a=truth[z];
    if(names[a]==-1)names[a]=next++;
    expected[i]=names[a];
   }
   for(int v:visits)assert(v>=r);
   opt.fill(-1);
 }
 bool verify(){
   reset();
   return !alternative(0,0,1,0,false);
 }
 bool passes(){
   // Quick rejection only. A nonzero start cannot be equivalent even
   // after optimizing outputs: 0 alone is fixed by a zero input.
   for(int a=1;a<m;a++)if(reject(truth,a))return false;
   // Altering a single successor destroys the uniform indegrees.
   for(int a=1;a<m;a++){
      Tab t=truth;t[0]=a;
      if(reject(t,0))return false;
   }
   return verify();
 }
 void show(){
    cout<<"word "<<b<<" "<<m<<" "<<k<<" "<<n<<" ";for(int i=0;i<n;i++)cout<<w[i];cout<<" ";for(int i=0;i<n;i++)cout<<y[i];cout<<endl;
 }
 void enumerate(int i,int c){
    if(i==n){
      eligible++;
      if(passes())winners++;
      return;
    }
    for(int x=0;x<b;x++){
      int z=b*c+x;
      if(visits[z]>=r)continue;
      w[i]=x;y[i]=(m*x+c)%b;
      visits[z]++;
      enumerate(i+1,truth[z]);
      visits[z]--;
    }
 }
 void sample(const string &word){
    assert(int(word.size())==n);
    for(int i=0;i<n;i++){w[i]=word[i]-'0';assert(0<=w[i]&&w[i]<b);}
    bool ok=verify();show();
    cout<<"verified "<<ok<<" recursive calls "<<calls<<endl;
    assert(ok);
 }
 void full(long long total,long long success){
   assert(n==r*R);
   enumerate(0,0);
   cout<<"scan "<<b<<" "<<m<<" "<<k<<" "<<n<<" "<<eligible<<" "<<winners<<endl;
   assert(eligible==total&&winners==success);
 }
};
int main(int argc,char**argv){
 Search<2,5>(1).sample("110000100011011001110111100100");
 Search<3,4>(1).sample("202112120101210112202212200011002100");
 Search<2,7>(1,1).sample("1001100000101101001010110011111000011110110");
 Search<2,7>(2).sample("1001000010111010100101001111001011011110111110100111000011010000110000");
 Search<4,5>(1).sample("303210333020010020112213313231322111303201021222330312002110");
 if(argc==2&&string(argv[1])=="--full"){
   Search<2,5>(1).full(600000,366);
   Search<2,7>(1).full(140000000,0);
 }
}
