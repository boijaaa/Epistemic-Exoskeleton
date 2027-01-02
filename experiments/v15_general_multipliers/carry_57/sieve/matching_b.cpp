#include "common.hpp"
long long c[15];
int id;
// Fix a matching or B as row 0, select B rows i,j,k.
// Enumerate every later compatible pair, with no additional shape condition.
void testTriple(Table&t,int i,int j,int k){
 c[0]++;
 rows[1]=V[i];rows[2]=V[j];rows[3]=V[k];
 if(!test.unique(rows,4))return;c[1]++;
 auto &a=t.edges[i],&b=t.edges[j],&d=t.edges[k];
 vector<int> ok;
 for(int z=k/64;z<t.w;z++){
   for(Bits f=a[z]&b[z]&d[z];f;f&=f-1){
     int l=64*z+__builtin_ctzll(f);if(l<=k)continue;
     c[2]++;
     rows[1]=V[l];rows[2]=V[i];rows[3]=V[j];if(!test.unique(rows,4))continue;c[3]++;
     rows[3]=V[k];if(!test.unique(rows,4))continue;c[4]++;
     rows[2]=V[j];if(!test.unique(rows,4))continue;c[5]++;
     rows[4]=V[i];if(!test.unique(rows,5))continue;c[6]++;
     for(int v:ok){
       if(!connected(V[v],V[l]))continue;
       rows[5]=V[v];c[7]++;
       if(!test.unique(rows,6))continue;
       c[8]++;cout<<"FOUND "<<id<<endl;for(int g=0;g<6;g++)cout<<ps(rows[g])<<endl;
     }
     ok.push_back(l);
   }
 }
}
void stats(int i){
 cout<<"step "<<i<<" ";for(int k=0;k<=8;k++)cout<<c[k]<<" ";cout<<cputime()<<endl;
}
int main(int argc,char**argv){
 assert(argc==2);id=atoi(argv[1]);prepare(id);
 Table t(M);
 for(auto i:lead){
   if(i>=mixed)break;
   auto &a=t.edges[i];
   for(int j=i+1;j<mixed;j++)if(a[j/64]>>(j%64)&1){
      auto &b=t.edges[j];
      for(int z=j/64;z<=(mixed-1)/64;z++)for(Bits f=a[z]&b[z];f;f&=f-1){
         int k=64*z+__builtin_ctzll(f);
         if(k>j&&k<mixed)testTriple(t,i,j,k);
      }
   }
   stats(i);
 }
 cout<<"DONE ";stats(0);
}
