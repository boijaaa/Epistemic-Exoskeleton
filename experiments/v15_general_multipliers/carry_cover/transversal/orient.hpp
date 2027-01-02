#include "full.hpp"
// For each type A row, choose a relabeling sending it to the fixed A row.
struct Orientation {
 unordered_map<uint64_t,int> index;
 unordered_map<uint64_t,Perm> tr;
 Orientation(){
   assert(kind(rows[0])==1);
   for(int i=0;i<mixed;i++) index.emplace(val(V[i]),repr[i]);
   Perm z;for(int i=0;i<12;i++)z[i]=i;
   do{do{
     auto v=val(permute(rows[0],z));
     if(tr.count(v))continue;
     Perm inv;for(int i=0;i<12;i++)inv[z[i]]=i;
     tr[v]=inv;
   }while(next_permutation(z.begin()+7,z.end()));}while(next_permutation(z.begin(),z.begin()+7));
   for(int i=0;i<mixed;i++)assert(permute(V[i],tr.at(val(V[i])))==rows[0]);
 }
 int rank(const Row&a,const Row&b){
    auto y=val(permute(b,tr.at(val(a))));
    auto it=index.find(y);
    return it==index.end()?-1:it->second;
 }
};
