#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
#ifdef NDEBUG
#error Keep assertions enabled
#endif
int main(int argc,char**argv){
  assert(argc==2);
  ifstream in(argv[1],ios::binary|ios::ate);assert(in);
  auto size=(size_t)in.tellg();assert(size%8==0);
  int N=size/8-2;
  vector<U> F(N+2),K(N+2);
  in.seekg(0);in.read((char*)F.data(),size);assert(in);
  auto J=[&](int t){return F[t] & (F[t]>>1);};
  const int G[2][6]={{5,9,11,15,17,19},{6,8,10,14,18,20}};
  const U mask=(1ULL<<63)-1;
  auto length=[&](int t){
    U h=(K[t]^0xccccccccccccccccULL)&mask;
    h^=-(h&1);
    assert(h&mask);
    return __builtin_ctzll(h)-1;
  };
  auto bits=[&](int t,int n){
      string a; for(int i=0;i<n;i++)a+='0'+int(K[t]>>i&1);
      return a;
  };
  auto c=[&](int t,int i){return (F[t]>>i&1)?0:2-(F[t+1]>>i&1);};
  int a=-1,num=0,hi[2]={0,0},maxL=-1,T=0;map<pair<int,int>,int> freq;
  assert(F[0]==~U(1)&&F[1]==1);
  for(int t=0;t<=N;t++){
    assert((F[t]&1)==U(t%2));
    K[t+1]=K[t]^J(t);
    U parity=K[t]^(K[t]<<1)^(t%2?~U(0):0);
    assert(((parity^F[t+1])&(mask-1))==0);
    // Two-time K recurrence, through the last interior site 61.
    if(t<N){
       U u=K[t]^(K[t]<<1)^(t%2?~U(0):0);
       u=(u&~U(1))|((t+1)%2);
       assert((((u&(u>>1))^J(t+1))&(mask>>1))==0);
    }
    if(!(J(t)&2))continue;
    int b=t+1;
    if(a>=0){
       int g=b-a;
       ++num;freq[{a%2,g}]++;
       int L=g<=3?0:length(a+3);
       if(g>3){
          assert(L==(g-1)/3&&G[a%2][(L-1)%6]+18*((L-1)/6)==g);
          int d=max(c(a+3,L),c(a+3,L+1));assert(g==3*L+1+d);
          for(int i=1;i<=L;i++){
             int u=b+2-3*i;
             assert(J(u)>>i&1);
             for(int s=a+3;s<u;s++)assert(!(J(s)>>i&1));
          }
       } else assert(g==2+a%2);
       for(int u=a;u<b;u++){
          int expect=u<a+2||g<4?0:u==a+2?1-a%2:(b-u+2)/3;
          assert(length(u)==expect);
       }
       if(g>hi[a%2]){
          hi[a%2]=g;
          cout<<"new "<<a%2<<" "<<a<<" "<<b<<" "<<g<<" "<<L<<" "<<bits(a+3,L+2)<<"\n";
       }
       if(L>maxL)maxL=L,T=a;
    }
    a=b;
  }
  cout<<"N "<<N<<" gaps "<<num<<" last "<<a<<" maxima "<<hi[0]<<" "<<hi[1]<<" maxL "<<maxL<<" first "<<T<<"\n";
  for(auto [p,n]:freq)cout<<p.first<<" "<<p.second<<" "<<n<<"\n";
}
