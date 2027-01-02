#include "boro.hpp"
#include "vec.hpp"
long long c[15];
int id=0;
void stats(int i){cout<<"step "<<i<<" ";for(int k=0;k<12;k++)cout<<c[k]<<" ";cout<<cputime()<<endl;}
int main(int argc,char**argv){
 vectors();prepare(id);
 Table t(M);
 int shard=atoi(argv[1]),nshard=atoi(argv[2]);int step=0;assert(0<=shard&&shard<nshard);
 vector<int> first;
 for(auto i:lead)if(i>=mixed&&i<one)first.push_back(i);
 if(argc>3)reverse(first.begin(),first.end());
 for(int i:first){
   if(step++%nshard!=shard)continue;
   auto &a=t.edges[i];
   Pair pi(rows[0],V[i]);vector<Shape> left(one),right(two);
   for(int j=0;j<one;j++)left[j]=pi.fill(V[j],0);
   for(int j=0;j<two;j++)right[j]=pi.fill(V[j],5);
   vector<vector<Bits>> ok(one);
   for(int j=i+1;j<one;j++)if(a[j/64]>>(j%64)&1){
     c[0]++; auto&b=t.edges[j];
     ok[j].resize((two+63)/64);
     for(int z=j/64;z<=(two-1)/64;z++)for(Bits f=a[z]&b[z];f;f&=f-1){
       int k=64*z+__builtin_ctzll(f);if(k<=j||k>=two)continue;
       c[1]++;if(!fast4(left[j],right[k]))continue;c[2]++;
       ok[j][k/64]|=1ull<<(k%64);
     }
   }
   for(int j=i+1;j<one;j++)if(a[j/64]>>(j%64)&1){
     auto&b=t.edges[j];Pair pj(rows[0],V[j]);Pair pij(V[i],V[j]);
     for(int z=j/64;z<=(one-1)/64;z++)for(Bits f=ok[j][z];f;f&=f-1){
       int k=64*z+__builtin_ctzll(f);if(k>=one)continue;
       c[3]++; Shape y=pj.fill(V[k],0), yy=pij.fill(V[k],0);
       vector<int> acc;
       for(int w=one/64;w<=(two-1)/64;w++)for(Bits d=ok[j][w]&ok[k][w];d;d&=d-1){
         int l=64*w+__builtin_ctzll(d);if(l<one)continue;c[4]++;
         if(!fast4(y,pj.fill(V[l],5)))continue;c[5]++;
         if(!fast4(yy,pij.fill(V[l],5)))continue;c[6]++;
         acc.push_back(l);
       }
       if(acc.size()<2)continue;
       rows[1]=V[i];rows[2]=V[j];rows[3]=V[k];
       vector<int> passed;
       for(int h=0;h<acc.size();h++){
         int l=acc[h];
         bool pair=!passed.empty();
         for(int x=h+1;!pair&&x<acc.size();x++)pair=connected(V[acc[x]],V[l]);
         if(!pair)continue;c[7]++;
         rows[4]=V[l];if(!test.unique(rows,5))continue;c[8]++;
         for(int u:passed)if(connected(V[u],V[l])){c[9]++;
           rows[5]=V[u];if(!test.unique(rows,6))continue;
           c[10]++;cout<<"FOUND 3"<<endl;for(int m=0;m<6;m++)cout<<ps(rows[m])<<endl;
         }
         passed.push_back(l);
       }
     }
   }
   stats(i);
 }
 cout<<"DONE ";stats(shard);
}
