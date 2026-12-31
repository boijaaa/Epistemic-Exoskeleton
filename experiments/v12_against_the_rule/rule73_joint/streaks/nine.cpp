// Start at relative time -6 with arbitrary waits to the right of a
// center that rings exactly on odd times. At each step the exterior
// is free to ring or not. Keep all paths supporting the desired run.
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
using namespace std;
int main(){
 constexpr int L=13; int p[L+1]={1};
 for(int i=1;i<=L;i++)p[i]=3*p[i-1];
 int M=p[L];
 auto wait=[&](int a,int i){return a/p[i-1]%3;};
 vector<array<int,2>> next(M);
 for(int a=0;a<M;a++)for(int phase=0;phase<2;phase++){
   int left=phase,b=0;
   for(int i=1;i<=L;i++){
     int u=wait(a,i),right=(i<L&&wait(a,i+1)==0);
     b+=p[i-1]*(u?u-1:1+(i==L?0:(left^right)));
     left=!u;
   }
   next[a][phase]=b;
 }
 for(int k:{8,17}){
   vector<unsigned char> cur(M,1),prev(M);
   vector<vector<unsigned char>> ok(7);
   int end=2*k;
   for(int t=end;t>=-6;t--){
     for(int a=0;a<M;a++){
       int b=next[a][(t+6)%2];
       bool can=cur[b]||(a<p[L-1]&&cur[b+p[L-1]]);
       if(t==-3)can=can&&a%3==0&&b%3==2;
       if(t>=0&&t%2==0)can=can&&a%3==0&&(t==end?(k==17||b%3==2):b%3==1);
       prev[a]=can;
     }
     cur.swap(prev);if(t<=0)ok[t+6]=cur;
   }
   cout<<"test "<<k<<endl;
   for(int t=-6;t<=0;t++){
     fill(prev.begin(),prev.end(),0);
     int count=0,bad=0;
     for(int a=0;a<M;a++)if(cur[a]&&ok[t+6][a]){
       count++;
       int b=next[a][(t+6)%2];
       prev[b]=1;
       if(a<p[L-1])prev[b+p[L-1]]=1;
       bool fine=(wait(a,6)==0)==bool((t+6)%2);
       if(t==-3)fine=fine&&wait(a,7)==0&&wait(b,7)==2;
       if(t==0)for(int j=1;j<=7;j++)fine=fine&&wait(a,j)==1-j%2;
       if(!fine)bad++;
     }
     cout<<t<<" "<<count<<" "<<bad<<endl;
     assert((k==8?count==0:count>0)&&bad==0);
     cur.swap(prev);
   }
 }
}
