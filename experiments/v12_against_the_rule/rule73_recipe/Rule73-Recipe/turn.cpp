#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
 assert(argc==2);
 vector<U> f(80000002);
 assert(ifstream(argv[1],ios::binary).read((char*)f.data(),f.size()*8));
 auto J=[&](int t,int i){assert(0<=t&&t<=80000000&&i<63);return (f[t]>>i&3)==3;};
 auto o=[&](int t){int x=0;if(!J(t,0))return -1;while(J(t+3*x+3,x+1))x++;return x;};
 auto a=[&](int t){int x=0;if(!J(t,0))return -1;while(t-3*x-3>=0&&J(t-3*x-3,x+1))x++;return x;};
 int record=0;
 int miss[4]={},N[25]={},good[25]={};
 for(int t=1;t+100<=80000000;t+=2){
   if(!J(t,0))continue;
   int n=o(t),m=a(t),z=min(n,m);
   if(z>record){record=z;cout<<"same T "<<t<<" in "<<m<<" out "<<n<<" minimum "<<z<<"\n";}
   if(n<8)continue;
   int r=a(t+52),p=o(t+54);
   N[n]++;good[n]+=(r>=5);
   if(n>=9)assert(r==5&&o(t+52)==0&&p>=0);
   if(n>=10)assert(p>=1);
   if(n>=11)assert(p>=2);
   if(n>=12)assert(p==2);
   for(int j=0;j<4;j++){
     bool fails[4]={r<5,p<1,p<2,p!=2};
     if(n==j+8 && !miss[j] && fails[j]){
       miss[j]=t;cout<<"lower witness "<<t<<" out "<<n<<" in52 "<<r<<" out54 "<<p<<"\n";
     }
   }
 }
 for(int i=0;i<4;i++)assert(miss[i]>0);
 for(int n=8;n<=15;n++)cout<<n<<" launches "<<N[n]<<" inward>=5 at +52 "<<good[n]<<"\n";
 cout<<"trailing candidates";
 for(int t=79999901;t+6<=80000000;t+=2)if(J(t,0)&&J(t+3,1)&&J(t+6,2)){assert(t+24<=80000000&&o(t)<8);cout<<" "<<t;}
 cout<<"\n";
}
