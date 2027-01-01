// Direct Rule 73 on x>=0, by symmetry, independent of clock acceleration.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(){
 const int T=1872290,M=T/64+12;
 vector<U> a(M),b(M); U*x=a.data()+1,*y=b.data()+1; x[0]=1;
 ofstream out("strips.csv");out<<"time,half_row,r,collision\n";
 int prev=0,L=0;vector<pair<int,int>> expected={{467385,4},{467391,6},{467403,8},{467419,10},{467435,14},{1872207,4},{1872213,6},{1872227,8},{1872241,10},{1872257,12}};
 for(int t=0;t<=T;t++){
    int n=t/64+2;
    x[n]=(t&1)?~U(0):0;
    assert((x[0]&1)==1-(t&1));
    if((t>=4029&&t<=4099)||(t>=20311&&t<=20381)||(t>=467377&&t<=467470)||(t>=1872199)){
      U u=x[0]^(t%2?0:~U(0));assert(u);
      int r=__builtin_ctzll(u);
      out<<t<<",";for(int i=0;i<55;i++)out<<((x[0]>>i)&1);
      out<<","<<r<<","<<(prev==1)<<'\n';
      if(prev==1 &&t>=467385){
        cout<<t<<" "<<r<<" "<<2*r-1<<endl;
        if(r>=4 && ((t>=467385 && t<=467435)||(t>=1872207&&t<=1872257))){
          assert(make_pair(t,r)==expected.at(L));L++;
        }
      }
      prev=r;
    }else prev=0;
    x[-1]=(x[0]&2)<<62;
    U *__restrict v=x,*__restrict w=y;
    for(int j=0;j<n;j++){
        U z=v[j],l=(z<<1)|(v[j-1]>>63),r=(z>>1)|(v[j+1]<<63);
        w[j]=~(z|l|r)|(z&(l^r));
    }
    y[n]=t%2?0:~U(0);swap(x,y);
 }
 assert(L==10);cout<<"Both chains agree with the direct Rule 73 rows."<<endl;
}
