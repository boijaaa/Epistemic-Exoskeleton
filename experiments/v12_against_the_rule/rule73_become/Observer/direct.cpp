// Independent binary simulation of the seed. Least significant bit = origin.
// The half-line is reflected at the origin, with the exact far field.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(){
 const int T=907276,n=T/64+8;
 vector<U>A(n),B(n); U*x=A.data()+1,*y=B.data()+1;
 x[0]=1;int largest=0;
 for(int t=0;t<=T;t++){
    U v0=x[0];
    assert((v0&1)==(1-(t&1)));
    U change=v0^(v0>>1);
    assert(change&((U(1)<<63)-1));
    int r=__builtin_ctzll(change);
    if(t==907275||t==907276){
       cout<<"time "<<t<<" origin "<<(v0&1)<<" initial identical edges "<<r
           <<" first different edge "<<r<<" equal central cells "<<(2*r+1)<<endl;
       assert(r==(t==907275?37:36));
    }
    if(t%2 && r>largest){largest=r;cout<<"record t "<<t<<" width "<<2*r+1<<endl;}
    int m=t/64+2;
    x[m]=(t&1)?~U(0):0;
    x[-1]=(x[0]&2)<<62;
    U *__restrict v=x,*__restrict w=y;
    for(int i=0;i<m;i++){
        U a=v[i],b=(a<<1)|(v[i-1]>>63),c=(a>>1)|(v[i+1]<<63);
        w[i]=~(a|b|c)|(a&(b^c));
    }
    if(t==52272||t==907276){
       string word;
       for(int i=0;i<21;i++)
         word+=((x[0]>>(2*i))&1)?(((y[0]>>(2*i))&1)?'2':'1'):'0';
       cout<<"time "<<t<<" clocks "<<word<<" x(1) "<<((x[0]>>1)&1)<<endl;
       assert(word==string(18,'1')+"211" && ((x[0]>>1)&1)==(t==907276));
    }
    y[m]=t%2?0:~U(0);swap(x,y);
 }
}
