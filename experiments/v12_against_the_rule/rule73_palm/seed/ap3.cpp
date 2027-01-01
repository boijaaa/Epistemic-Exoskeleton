#include <bits/stdc++.h>
#include <omp.h>
#ifdef __AVX512BW__
#include <immintrin.h>
#endif
using namespace std;
struct Sample{int ones,adj;uint64_t center;};
using U=uint16_t;using L=long long;
int main(int argc,char**argv){
 int N=atoi(argv[2]),stride=argc>3?atoi(argv[3]):28,start=argc>4?atoi(argv[4]):504;
 assert(start>=1&&stride>=1&&start%stride==0);
 vector<Sample>v(N+1);
 ifstream in(argv[1],ios::binary);in.read((char*)v.data(),v.size()*sizeof(Sample));assert(in);
 L total=0,n2=0,n3=0,n4=0,m3=0,m4=0;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:total,n2,n3,n4,m3,m4)
 for(int r=0;r<stride;r++){
   int n=(N-r)/stride+1;
   vector<U>a(n);vector<int>b(n),c(n);
   for(int i=0;i<n;i++){auto s=v[r+stride*i];a[i]=b[i]=s.ones;c[i]=s.adj;}
   for(int d=start/stride;3*d<n;d++){
      int limit=n-3*d;total+=limit;
      auto test=[&](int j){
          if(b[j]+b[j+2*d]!=2*b[j+d])return;
          n2++;
          if(b[j+d]+b[j+3*d]!=2*b[j+2*d])return;
          n3++;
          if(c[j]+c[j+2*d]!=2*c[j+d])return;
          n4++;
          if(c[j+d]+c[j+3*d]!=2*c[j+2*d])return;
          m3++;
          int t=r+j*stride,p=d*stride;
          _Pragma("omp critical")
          {cout<<"finalist T="<<t<<" p="<<p; for(int s=0;s<=3;s++) {auto a=v[t+s*p];cout<<" ("<<a.ones<<","<<a.adj<<","<<(t+s*p<N?v[t+s*p+1].ones:-1)<<")";}cout<<endl;}
          if(t+3*p<N&&v[t+p+1].ones+v[t+3*p+1].ones!=2*v[t+2*p+1].ones)return;
          m4++;
          #pragma omp critical
          cout<<"candidate "<<r+j*stride<<" "<<d*stride<<endl;
      };
      int j=0;
#ifdef __AVX512BW__
      for(;j+32<=limit;j+=32){
          auto x=_mm512_loadu_si512(a.data()+j),y=_mm512_loadu_si512(a.data()+j+d),z=_mm512_loadu_si512(a.data()+j+2*d);
          uint32_t bits=_mm512_cmpeq_epi16_mask(_mm512_add_epi16(x,z),_mm512_add_epi16(y,y));
          while(bits){test(j+__builtin_ctz(bits));bits&=bits-1;}
      }
#endif
      for(;j<limit;j++)if(U(a[j]+a[j+2*d])==U(2*a[j+d]))test(j);
   }
 }
 L m=N/3/stride-start/stride+1;
 assert(total==m*(N+1-3*start)-3*stride*m*(m-1)/2);
 cout<<"N stride p_min total N2 N3 A2 A3 next3\n"
     <<N<<" "<<stride<<" "<<start<<" "<<total<<" "<<n2<<" "<<n3<<" "<<n4<<" "<<m3<<" "<<m4<<endl;
}
