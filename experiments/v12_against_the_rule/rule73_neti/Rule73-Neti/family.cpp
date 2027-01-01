#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int f(int a,int b,int c){return b==2?0:b+((a==b)^(b==c));}
U fold2(U a,int n){
 int y=a%3;a/=3;int z=a%3;a/=3;
 U res=0,m=1;
 for(int j=2;j<n;j++){int x=a%3;a/=3;res+=m*f(x,z,y);m*=3;y=z;z=x;}
 return res;
}
const string P="120010101002",B="120002";
using V=vector<U>;
int main(int argc,char**argv){
 int d=argc>1?atoi(argv[1]):7;
 assert(d>=2&&d<=12);
 U half=1;for(int i=0;i<d;i++)half*=3;
 U N=half*half;
 vector<unsigned char> tab={0,1,2};
 for(int j=1;j<=min(d,7);j++){
   vector<unsigned char> u(tab.size()*9);
   for(U i=0;i<u.size();i++)u[i]=tab[fold2(i,2*j+1)];
   tab.swap(u);
 }
 auto val=[&](U x){
    for(int j=d;j>7;j--)x=fold2(x,2*j+1);
    return tab[x];
 };
 // Initially the t-9 center is 1. Read it explicitly, enforcing reflection.
 V Z;
 for(U i=0;i<half;i++){
    U a=i,v=0;
    for(int j=0;j<d;j++){v=v*3+a%3;a/=3;}
    U w=(v*3+1)*half+i;
    assert(val(w)==1);
    Z.push_back(w%N);
 }
 auto read=[&](V a,string s){
    for(char c:s){
       V b;b.reserve(a.size()*2);
       for(U x:a)for(U y=3*x;y<3*x+3;y++)if(val(y)==c-'0')b.push_back(y%N);
       sort(b.begin(),b.end());b.erase(unique(b.begin(),b.end()),b.end());a.swap(b);
    }
    return a;
 };
 cout<<"depth "<<d*2<<" q0 terminal "<<read(Z,B.substr(1)).size()<<endl;
 assert(!read(Z,B.substr(1)).empty());
 V S=read(Z,P.substr(1));
 for(int q=1;q<40;q++){
    auto k=read(S,B).size();cout<<"q "<<q<<" states "<<S.size()<<" terminal "<<k<<endl;assert(k);
    V T=read(S,P);
    if(T==S){cout<<"fixed "<<q<<endl;break;}
    assert(q!=39);
    S.swap(T);
 }
 for(string s:{"120010101001110010101002120002","120010101002121001110012120002","120010101002120010101002120002"}){
    cout<<s<<' '<<read(Z,s.substr(1)).size()<<endl;
 }
}
