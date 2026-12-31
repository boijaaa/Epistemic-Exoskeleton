// Independent original binary Rule 73. Scalar time loop, SIMD on packed cells.
// Only the positive half is needed; bit 0 is the origin. No clocks in the update.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
inline U next73(U l,U c,U r){return ~(l|c|r)|(c&(l^r));}
int main(int argc,char**argv){
 const int T=argc>1?stoi(argv[1]):4746824,I=argc>2?stoi(argv[2]):64730;
 assert(T>=40 && I>=10 && T<100000000 && I<T);
 const int N=T+131, top=2*(I+60);
 int n=N/64+10;
 vector<U> a(n),b(n);a[0]=1;
 vector<string> ev;
 vector<vector<int>> hits(4);
 for(int t=0;t<=N;t++){
    if(t>=T-26){
       auto bit=[&](int i){return (a[i/64]>>(i%64))&1;};
       string s;
       for(int i=I-10;i<I+60;i++)s+='0'+bit(2*i);
       ev.push_back(s);
       for(int j=0;j<4;j++)if(t>=T && bit(2*I+1+(j==3?34:24*j)))hits[j].push_back(t-T);
    }
    // Uniform exterior is white at even times and black at odd times.
    int m=min(t/64+2,(N-t+top)/64+3);
    a[m]=0-U(t%2);
    U left=(a[0]<<1)|((a[0]>>1)&1);
    b[0]=next73(left,a[0],(a[0]>>1)|(a[1]<<63));
    #pragma omp simd
    for(int i=1;i<m;i++)
      b[i]=next73((a[i]<<1)|(a[i-1]>>63),a[i],(a[i]>>1)|(a[i+1]<<63));
    // Newly exposed word is all background.
    b[m]=0-U((t+1)%2);
    a.swap(b);
 }
 cout<<"T "<<T<<" I "<<I<<"\n";
 for(int t=-25;t<=10;t++){
    string w;
    for(int i=0;i<70;i++) w+=ev[t+26][i]=='0'?'0':ev[t+27][i]=='0'?'1':'2';
    cout<<t<<" "<<w.substr(0,10)<<" "<<w.substr(10,12)<<" "<<w.substr(22,12)<<" "<<w.substr(34,12)<<" "<<w.substr(46)<<"\n";
    if(t==0){
      int m=0;while(m<60 && w[10+m]=="000220220000"[m%12])m++;
      cout<<"match "<<m<<"\n";
      if(T==4746824 && I==64730)assert(m==38);
    }
 }
 for(int j=0;j<4;j++){
    cout<<"black at x="<<2*I+1+(j==3?34:24*j)<<" offsets";
    for(int x:hits[j])cout<<" "<<x;
    cout<<"\n";
 }
}
