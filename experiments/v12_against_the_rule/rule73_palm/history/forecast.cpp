#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
 ifstream input(argv[1],ios::binary|ios::ate);
 int n=input.tellg()/8;input.seekg(0);vector<U>a(n);input.read((char*)a.data(),8LL*n);assert(input);
 int cnt[5][65]={},mx[5]={},p[5]={},P=0,tot=0;
 for(int D=2;D+3<n;D+=2)if((a[D]&6)==6){
   int k=1;while(k<4 && (a[P+3+2*k]&2))k++;
   int r=0;while(r<63 && 3*r<=D+3 && ((a[D+3-3*r]>>r)&3)==3)r++;
   assert(r<63);--r;assert(r>=1);
   if(k==4){assert(r<=2);}
   else{
     // Use just the low (r+1+floor(d/2))+1 waits at the preceding D.
     int d=k==1?5:4+2*k;
     U target=k==1?0x5555555555555555ULL:0xaaaaaaaaaaaaaaaaULL;
     U m=(U(1)<<(r+2+d/2))-1;
     U x=a[P]&m, y=a[P+1]&m;
     for(int j=2;j<=d;j++){
        U z=~(y|(x&((x<<1 | ((x>>1)&1))^(x>>1))));
        x=y;y=z;
     }
     assert((y^target)!=0 && __builtin_ctzll(y^target)==r+1);
     assert((a[P+d]^target)!=0 && __builtin_ctzll(a[P+d]^target)==r+1);
   }
   if(r>mx[k]){mx[k]=r;p[k]=P;}
   cnt[k][r]++;tot++;P=D;
 }
 cout<<"complete "<<tot<<endl;
 for(int k=1;k<=4;k++){
    cout<<"k "<<k<<(k==4?"+":"")<<" max "<<mx[k]<<" P "<<p[k]<<endl;
    for(int r=1;r<=mx[k];r++)cout<<r<<"="<<cnt[k][r]<<" ";
    cout<<endl;
 }
}
