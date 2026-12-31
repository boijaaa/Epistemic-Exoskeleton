#include <bits/stdc++.h>
using namespace std;
using U=unsigned; using W=uint64_t;
int m,t[26],n,N; U full;
vector<unsigned char> valid;
inline W step(W b) {
  U f=b,y=b>>32;
  U r=f&(((f<<1)|(f>>(m-1)))^((f>>1)|(f<<(m-1))));
  return (~(f|y)&full)|(W(r)<<32);
}
inline int digit(W b,int i){return ((b>>i)&1)?0:(b>>(i+32)&1)?2:1;}
void sieve(){
 n=min(m,12); N=1;for(int i=0;i<n;i++)N*=3;
 valid.assign(N,1);
 for(int it=0;it<80;++it){
   vector<unsigned char> out(N);
   for(int z=0;z<N;++z)if(valid[z]){
    int y=z,a[16];
    for(int j=n;j>0;j--,y/=3)a[j]=y%3;
    auto upd=[&](int i){return a[i]?a[i]-1:1+((a[i-1]==0)^(a[i+1]==0));};
    int w=0;for(int j=2;j<n;j++)w=w*3+upd(j);
    for(a[0]=0;a[0]<3;a[0]++)if(valid[a[0]*(N/3)+z/3])
     for(a[n+1]=0;a[n+1]<3;a[n+1]++)if(valid[z*3%N+a[n+1]])
       out[upd(1)*(N/3)+w*3+upd(n)]=1;
   }
   for(int i=0;i<N;i++)out[i]&=valid[i];
   if(out==valid)break;
   valid.swap(out);
 }
 cerr<<"valid "<<n<<" "<<count(valid.begin(),valid.end(),1)<<endl;
}
vector<W>A;
long long candidates;
void gen(int i,int p,int s,W b){
 if(i==m+1){
  if(m%p)return;
  for(int j=1;j<n;++j){s=(s*3+t[j])%N;if(!valid[s])return;}
  ++candidates;
  for(int j=0;j<32;j++)b=step(b);
  A.push_back(b);
  return;
 }
 int h=t[i-p];
 for(int a=h;a<3;a++){
  int v=(s*3+a)%N;if(i>=n&&!valid[v])continue;
  t[i]=a;
  gen(i+1,h==a?p:i,v,b|(a==0?1ULL<<(i-1):a==2?1ULL<<(i+31):0));
 }
}
int main(int argc,char**argv){
 m=atoi(argv[1]);assert(m>=6&&m<=24);full=(1u<<m)-1;
 sieve();gen(1,1,0,0);cerr<<"candidates "<<candidates<<endl;
 sort(A.begin(),A.end()); A.erase(unique(A.begin(),A.end()),A.end());
 cerr<<"distinct "<<A.size()<<endl;
 unordered_set<W>seen; set<string>cyc;
 for(auto a:A){
  if(seen.count(a))continue;
  vector<W> path;W v=a;
  while(!seen.count(v)){
    seen.insert(v);path.push_back(v);v=step(v);
  }
  auto k=find(path.begin(),path.end(),v);
  for(;k!=path.end();k++){
    string s;for(int i=0;i<m;++i)s+=char('0'+digit(*k,i));
    for(int i=0;i<m;i++){cyc.insert(s);rotate(s.begin(),s.begin()+1,s.end());}
  }
 }
 cerr<<"cycle "<<cyc.size()<<endl;
 for(auto s:cyc)cout<<s<<'\n';
}
