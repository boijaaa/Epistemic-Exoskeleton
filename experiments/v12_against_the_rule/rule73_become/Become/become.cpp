// Self-replacement by a loop and move, without retaining teachers.
// Bit 0 is the leftmost cell. All rules are reflection symmetric.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Rule {int h; unordered_map<U,int> table;};
using Row=vector<unsigned char>;
// Only even times are stored across pairs of steps. For the second F step
// background is 1. Use a fixed strip sufficiently large for the training run.
Row apply_one(const Row&x,const Rule&r,int outside){
 int n=x.size(),h=r.h;U m=(U(1)<<(2*h+1))-1;
 auto bit=[&](int i){return i<0||i>=n?outside:int(x[i]);};
 U z=0;for(int j=-h;j<=h;j++)z|=U(bit(j))<<(j+h);
 Row y(n);
 for(int i=0;i<n;i++){
    y[i]=r.table.at(z);
    z=(z>>1)|(U(bit(i+h+1))<<(2*h));assert(z<=m);
 }
 return y;
}
Rule handoff(const Rule&teacher,int last,int target){
 int h=teacher.h*2;
 Rule student{h,{}};
 int half=last+3*h;
 Row x(2*half+1);x[half]=1;
 int t=0;
 for(;t<=last;t+=h){
   auto y=apply_one(apply_one(x,teacher,0),teacher,teacher.h==1);
   U v=0;int lo=half-t-h,hi=half+t+h;
   for(int j=-h;j<=h;j++)v|=U(x[lo+j])<<(j+h);
   int oldsize=student.table.size();
   for(int j=lo;j<=hi;j++){
     auto [it,added]=student.table.emplace(v,y[j]);
     assert(it->second==y[j]);v=(v>>1)|(U(x[j+h+1])<<(2*h));
   }
   if(h==16 && t>last-32) cout<<"time "<<t<<" new "<<int(student.table.size())-oldsize<<endl;
   x.swap(y);
   if(target && (int)student.table.size()==target)break;
 }
 cout<<"step "<<h<<" training through time "<<min(last,t)<<" patterns "<<student.table.size()<<endl;
 if(target){
   ofstream out("table"+to_string(h)+".txt");
   for(auto [v,y]:map<U,int>(student.table.begin(),student.table.end()))out<<v<<" "<<y<<"\n";
   assert((int)student.table.size()==target);
 }
 return student;
}
int main(){
 Rule current{1,{}};for(int j=0;j<8;j++)current.table[j]=73>>j&1;
 for(auto [last,n]:vector<pair<int,int>>{{64,23},{512,150},{16384,5104},{2048,0}}){
    current=handoff(current,last,n);
 }
}
