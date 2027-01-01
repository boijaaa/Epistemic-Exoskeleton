// Discard the teacher at the end of build(). Keep a standalone list
// of 33-cell inputs, with the output encoded in bit 33. Input bit 0 is left.
#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr int M=(1<<17)-1;
constexpr U W=U(1)<<33;
struct Student{
 vector<U> table;
 void compile(const vector<int>& a,U w,int size,U result){
   if(size==33){
     ++paths;
     if(a[result]<0)return;
     table.push_back(w+W*a[result]);return;
   }
   for(int b=0;b<2;b++){
     U z=w|(U(b)<<size);int y=a[(z>>(size-16))&M];
     if(y>=0)compile(a,z,size+1,result|(U(y)<<(size-16)));
   }
 }
 long long paths=0;
 void build(){
  vector<int> a(M+1,-1);ifstream f("table8.txt");int x,y;
  while(f>>x>>y)a[x]=y;
  assert(count(a.begin(),a.end(),-1)==M+1-5104);
  for(int i=0;i<=M;i++)if(a[i]>=0)compile(a,i,17,a[i]);
 }
};
int main(){
 Student s;s.build();
 long long ones=0;
 for(auto v:s.table){
    U z=v%W;
    for(int n=31;n>=1;n-=2)z=(~(z|z>>1|z>>2)|((z>>1)&(z^z>>2)))&((U(1)<<n)-1);
    assert(z==v/W);ones+=z;
 }
 cout<<"all subwindows known "<<s.paths<<" compiled "<<s.table.size()<<" output 1 "<<ones<<" verified "<<s.table.size()<<endl;
}
