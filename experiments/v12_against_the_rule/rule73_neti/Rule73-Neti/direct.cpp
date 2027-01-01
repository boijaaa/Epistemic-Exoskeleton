// Independent binary rule. Check the four times without clock acceleration.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(){
 const int ts[]={12657,28501,384861,1170837};
 const string words[]={"120002","101002120002","120010101002120002","110012120010101002120002"};
 int T=ts[3],n=T/64+8;
 vector<U>A(n),B(n);
 U*x=A.data()+1,*y=B.data()+1;
 x[0]=1;int j=0;U prior=0; string u;
 for(int t=0;t<=T;t++){
    if(t==ts[j]-9)prior=x[0];
    if(t==ts[j]-8){
       u.clear();
       for(int i=0;i<(int)words[j].size();i++){
           u+=((prior>>(2*i))&1)?(((x[0]>>(2*i))&1)?'2':'1'):'0';
       }
       assert(u==words[j]);
    }
    if(t==ts[j]-1){
       U q=x[0];int k=0;
       while((q&3)==1){k++;q>>=2;}
       assert(k==6*j+1 && (q&3)==0);
    }
    if(t==ts[j]){
       assert(x[0] && __builtin_ctzll(x[0])==2*(6*j+1));
       cout<<t<<" "<<u<<" "<<4*(6*j+1)-1<<endl;
       j++;if(j==4)break;
    }
    int m=t/64+2;
    x[m]=(t&1)?~U(0):0;
    x[-1]=(x[0]&2)<<62;
    U *__restrict v=x,*__restrict w=y;
    for(int i=0;i<m;i++){
        U a=v[i],b=(a<<1)|(v[i-1]>>63),c=(a>>1)|(v[i+1]<<63);
        w[i]=~(a|b|c)|(a&(b^c));
    }
    y[m]=t%2?0:~U(0);swap(x,y);
 }
 assert(j==4);
}
