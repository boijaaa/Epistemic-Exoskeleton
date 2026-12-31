// Exact clock histories with mirror symmetry and spatial period dividing 12k.
// A half-ring stores clocks 0..6k inclusive, one digit per clock.
// Clock 0 alternates 0,1. Clock 6k also has identical neighbours by reflection.
// g++ -O3 -std=c++17 rings.cpp -o half && ./half
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
static vector<uint64_t> parents;
static int n;
int digit(uint64_t x,int i){return int((x>>(2*i)) & 3);}
int rule(int l,int m,int r) {return m ? m-1 : 1+((l==0)^(r==0));}
void generate(uint64_t y,uint64_t x,int i){
 if(i==n){
  if(rule(digit(x,n-2),digit(x,n-1),digit(x,n-2))==digit(y,n-1))
   parents.push_back(x);
  return;
 }
 int desired=digit(y,i);
 // 0 can only come from 1, 1 from 0 or 2, and 2 only from 0.
 int first=desired==0 ? 1:0;
 int last=desired==1 ? 2:first;
 for(int v=first;v<=last;v+=2){
  if(i>=2 && rule(digit(x,i-2),digit(x,i-1),v)!=digit(y,i-1))continue;
  generate(y,x|(uint64_t(v)<<(2*i)),i+1);
 }
}
int main(int argc,char **argv){
 int max_k=argc>1?stoi(argv[1]):3;
 if(max_k<1 || max_k>5) return 2;
 for(int k=1;k<=max_k;k++){
  n=6*k+1;
  uint64_t w=0;
  for(int i=1;i<n;i++)w|=uint64_t("000220220000"[(i-1)%12]-'0')<<(2*i);
  vector<uint64_t> rows{w};
  cout<<"period "<<12*k<<endl;
  for(int d=1;;d++){
   parents.clear();
   // Clock 0 is the left endpoint with alternation imposed.
   for(auto y:rows)generate(y,1-digit(y,0),1);
   if(parents.empty()){
    cout<<"first empty depth "<<d<<", previous count "<<rows.size()<<", witness [0.."<<n-1<<"] ";
    for(int i=0;i<n;i++) cout<<digit(rows.front(),i);
    cout<<endl;
    break;
   }
   rows.swap(parents);
   if(rows.size()>5000000){cout<<"resource limit at depth "<<d<<endl;return 1;}
  }
 }
}
