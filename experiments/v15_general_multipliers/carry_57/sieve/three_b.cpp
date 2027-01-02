#include "common.hpp"
long long c[14];
int id;
// Fix a B as row 0 and choose two other B rows i,j.
// At least two of the three remaining rows have just one singleton.
// Choose those two rows first, using increasing indices throughout.
void testPair(Table&t,int i,int j){
 c[0]++;
 auto &a=t.edges[i],&b=t.edges[j];
 vector<int> ok;
 for(int z=j/64;z<=(one-1)/64;z++)for(Bits f=a[z]&b[z];f;f&=f-1){
   int k=64*z+__builtin_ctzll(f);
   if(k<=j||k>=one)continue;
   c[1]++;
   rows[1]=V[i];rows[2]=V[j];rows[3]=V[k];
   if(!test.unique(rows,4))continue;c[2]++;
   for(int l:ok){
     if(!connected(V[l],V[k]))continue;c[3]++;
     rows[1]=V[k];rows[2]=V[l];rows[3]=V[i];if(!test.unique(rows,4))continue;c[4]++;
     rows[3]=V[j];if(!test.unique(rows,4))continue;c[5]++;
     rows[4]=V[i];if(!test.unique(rows,5))continue;c[6]++;
     for(int g=k/64;g<t.w;g++)for(Bits x=a[g]&b[g];x;x&=x-1){
       int v=64*g+__builtin_ctzll(x);if(v<=k)continue;
       if(!connected(V[k],V[v])||!connected(V[l],V[v]))continue;c[7]++;
       rows[1]=V[i];rows[2]=V[j];rows[3]=V[v];if(!test.unique(rows,4))continue;c[8]++;
       rows[4]=V[k];if(!test.unique(rows,5))continue;c[9]++;
       rows[5]=V[l];if(!test.unique(rows,6))continue;
       c[10]++;cout<<"FOUND "<<id<<endl;for(int m=0;m<6;m++)cout<<ps(rows[m])<<endl;
     }
   }
   ok.push_back(k);
 }
}
void stats(int i){
 cout<<"step "<<i<<" ";for(int k=0;k<=10;k++)cout<<c[k]<<" ";cout<<cputime()<<endl;
}
int main(int argc,char**argv){
 assert(argc==3); id=7;prepare(id);
 Table t(M);
 int shard=atoi(argv[1]),nshard=atoi(argv[2]);int step=0;assert(0<=shard&&shard<nshard);
 for(auto i:lead){
   if(i>=mixed)break;
   if(step++%nshard!=shard)continue;
   auto &a=t.edges[i];
   for(int j=i+1;j<mixed;j++)if(a[j/64]>>(j%64)&1)testPair(t,i,j);
   stats(i);
 }
 cout<<"DONE ";stats(shard);
}
