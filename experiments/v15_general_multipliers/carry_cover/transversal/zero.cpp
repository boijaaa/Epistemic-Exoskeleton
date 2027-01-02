#include "orient.hpp"
#include "fast.hpp"
long long c[15];
int id;
void stats(int i){cout<<"step "<<i<<" ";for(int k=0;k<12;k++)cout<<c[k]<<" ";cout<<cputime()<<endl;}
inline bool direct(int i,int j,int k,int v){
 Pair p(V[i],V[j]);return fast4(p.fill(V[k],0),p.fill(V[v],5));
}
int main(int argc,char**argv){
 vectors();id=atoi(argv[1]);prepare(id);
 Orientation ord;Table t(M);
 int shard=atoi(argv[2]),nshard=atoi(argv[3]);int step=0;assert(0<=shard&&shard<nshard);
 vector<int> first;
 for(auto i:lead)if(i<mixed && ord.rank(V[i],rows[0])>=i)first.push_back(i);
 cout<<"pair_orbits "<<first.size()<<endl;
 if(argc>4)reverse(first.begin(),first.end());
 for(int i:first){
   if(step++%nshard!=shard)continue;
   auto a=t.edges[i];
   for(int j=i+1;j<mixed;j++)if(a[j/64]>>(j%64)&1)
       if(ord.rank(V[j],rows[0])<i || ord.rank(V[j],V[i])<i || ord.rank(V[i],V[j])<i)
          a[j/64]&=~(1ull<<(j%64));
   Pair pi(rows[0],V[i]);vector<Shape> left(one),right(one);
   for(int j=0;j<one;j++){left[j]=pi.fill(V[j],0);right[j]=pi.fill(V[j],5);}
   vector<vector<Bits>> ok(one,vector<Bits>((one+63)/64));
   for(int j=i+1;j<one;j++)if(a[j/64]>>(j%64)&1){
     c[0]++; auto&b=t.edges[j];
     for(int z=j/64;z<=(one-1)/64;z++)for(Bits f=a[z]&b[z];f;f&=f-1){
       int k=64*z+__builtin_ctzll(f);if(k<=j||k>=one)continue;
       c[1]++;if(!fast4(left[j],right[k]))continue;c[2]++;
       ok[j][k/64]|=1ull<<(k%64);
     }
   }
   for(int j=i+1;j<mixed;j++)if(a[j/64]>>(j%64)&1){
     auto&b=t.edges[j];Pair pj(rows[0],V[j]);Pair pij(V[i],V[j]);
     for(int z=j/64;z<=(one-1)/64;z++)for(Bits f=ok[j][z];f;f&=f-1){
       int k=64*z+__builtin_ctzll(f);
       Shape y=pj.fill(V[k],0), yy=pij.fill(V[k],0);
       for(int w=z;w<=(one-1)/64;w++)for(Bits d=ok[j][w]&ok[k][w];d;d&=d-1){
         int l=64*w+__builtin_ctzll(d);c[3]++;
         if(!fast4(y,pj.fill(V[l],5)))continue;c[4]++;
         if(!fast4(yy,pij.fill(V[l],5)))continue;c[5]++;
         rows[1]=V[i];rows[2]=V[j];rows[3]=V[k];rows[4]=V[l];
         if(!test.unique(rows,5))continue;c[6]++;
         for(int g=l/64;g<t.w;g++)for(Bits x=a[g]&b[g]&t.edges[k][g]&t.edges[l][g];x;x&=x-1){
           int v=64*g+__builtin_ctzll(x);if(v<=l)continue;c[7]++;
           if(!fast4(left[j],pi.fill(V[v],5))||!fast4(left[k],pi.fill(V[v],5)))continue;c[8]++;
           rows[5]=V[v];if(!test.unique(rows,6))continue;
           c[9]++;cout<<"FOUND 4"<<endl;for(int m=0;m<6;m++)cout<<ps(rows[m])<<endl;
         }
       }
     }
   }
   stats(i);
 }
 cout<<"DONE ";stats(shard);
}
