// Scan all nonnegative clock starts. No moving-wall formula, no ring boundary.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int B=512,W=480,H=B/64+3,SIZE=W+2*H+10;
struct Buffers{alignas(64) U x[SIZE],y[SIZE],z[SIZE],u[SIZE],v[SIZE],test[SIZE];};
inline U rd(U a,U b,int s){return (a>>s)|(b<<(64-s));}
inline U key(U a,U b){
  // candidate start of two copies: 111001001111, twice, in firing bits.
  U x=a & rd(a,b,12);
  U v=x & (x>>1) & (x>>2);
  U p=v & (x>>5) & (v>>8) & (x>>11);
  return p & ~((a>>3)|(a>>4)|(a>>6)|(a>>7));
}
int main(int argc,char **argv){
 int N=argc>1?stoi(argv[1]):100000; assert(N>0 && N<=100000000);
 vector<U> a(N/128+2048,~U(0)),b(a.size(),0),c(a.size()),d(a.size());
 a[0]^=1; b[0]=1;
 vector<tuple<int,int,int,string>> hits;
 vector<U> h1(a.size()),h2(a.size()),h3(a.size()),o1(a.size()),o2(a.size()),o3(a.size());
 double base=omp_get_wtime();
 #pragma omp parallel
 {
 Buffers buf;
 for(int t=0;t<=N;t+=B){
    int cut=t/128+1,count=cut+H;
    #pragma omp for schedule(static,1)
    for(int from=0;from<count;from+=W){
     int end=min(from+W,count),lo=max(0,from-H),hi=end+H,len=hi-lo;
     U *x=buf.x,*y=buf.y,*z=buf.z,*u=buf.u,*v=buf.v,*test=buf.test;
     for(int i=0;i<len;i++){int j=i+lo;x[i]=j<cut?a[j]:~U(0);y[i]=j<cut?b[j]:0; z[i]=j<cut?h1[j]:0;u[i]=j<cut?h2[j]:~U(0);v[i]=j<cut?h3[j]:0;}
     for(int s=0;s<B;s++){
       U found=0;
       #pragma omp simd reduction(|:found)
       for(int i=from-lo;i<end-lo;i++){
          U v=(key(x[i],x[i+1])&0xffffffffULL)|(key(rd(x[i],x[i+1],32),rd(x[i+1],x[i+2],32))<<32);
          // Only low 32 bits of each test are free of truncation.
          test[i]=v; found|=v;
       }
       if(found && t+s<=N)for(int i=from-lo;i<end-lo;i++){
         for(U p=test[i];p;p&=p-1){
           int k=__builtin_ctzll(p);
           int start=(lo+i)*64+k;
           if(start>(t+s+2)/2) continue;
           int m=0;
           for(;m<72;m++){
             int j=i+(k+m)/64,r=(k+m)%64;
             int val=(x[j]>>r&1)?0:(y[j]>>r&1)?1:2;
             if(val!="000220220000"[m%12]-'0')break;
           }
           if(m>=24){
             string history;
             for(int q=0;q<m/12;q++){
                string pre;
                for(int e=0;e<12;e++){
                  int j=i+(k+12*q+e)/64,r=(k+12*q+e)%64;
                  pre+=((v[j]>>r)&1)?'0':((u[j]>>r)&1)?'1':'2';
                }
                const string types[]={"001021201001","100220000100","010000220010","010000221001","001220000100"};
                int ix=find(types,types+5,pre)-types; assert(ix<5);
                history+=char('A'+ix);
             }
             
             #pragma omp critical
             {hits.push_back({t+s,start,m,history}); if(m>=36)cerr<<"hit "<<t+s<<" "<<start<<" "<<m<<endl;}
           }
         }
       }
       swap(v,u);swap(u,z); // z becomes free, u and v carry t-1 and t-2
       U left=x[0]<<1|((x[0]>>1)&1);
       z[0]=~(y[0]|(x[0]&(left^(x[0]>>1|x[1]<<63))));
       #pragma omp simd
       for(int i=1;i<len-1;i++){
         U l=(x[i]<<1)|(x[i-1]>>63),r=rd(x[i],x[i+1],1);
         z[i]=~(y[i]|(x[i]&(l^r)));
       }
       z[len-1]=0;swap(x,y);swap(y,z);
     }
     for(int j=from;j<end;j++){c[j]=x[j-lo];d[j]=y[j-lo];o1[j]=z[j-lo];o2[j]=u[j-lo];o3[j]=v[j-lo];}
    }
    #pragma omp single
    {
     a.swap(c); b.swap(d); h1.swap(o1);h2.swap(o2);h3.swap(o3);
     if(t%524288==0)cerr<<t<<" "<<hits.size()<<" "<<omp_get_wtime()-base<<endl;
    }
 }
 }
 sort(hits.begin(),hits.end());
 for(auto [t,i,m,r]:hits)cout<<t<<" "<<i<<" "<<m<<" "<<r<<"\n";
}
