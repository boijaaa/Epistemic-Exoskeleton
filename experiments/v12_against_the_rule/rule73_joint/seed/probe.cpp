// Exact three-step preimage constraint intersected with the actual orbit.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Info{int id; U next;};
U rot(U s,int n,int k){k%=n;return ((s>>k)|(s<<(n-k)))&((1ULL<<n)-1);}
U following(U x,int n){
  for(int i=0;i<7;i++){
    U a=rot(x,n,n-1),b=rot(x,n,1);
    x=(((a^b)&x)|~(x|a|b))&((1ULL<<n)-1);
  }
  return rot(x,n,4);
}
U get(const vector<U>& a,int i){
  int k=i/64,m=i%64;
  return m?(a[k]>>m)|(a[k+1]<<(64-m)):a[k];
}
struct Record{int once=0,twice=0,thrice=0,atWall=0,first=-1,gap=-1,run=0,end=-1,rgap=-1;};
struct Track {U want;int t=0;};
struct Query{int x,n;U word;};
int main(int argc,char**argv){
  const int M=argc>1?stoi(argv[1]):65536,D=argc>2?stoi(argv[2]):64;
  ifstream f("../materials/phases.csv");string s;getline(f,s);
  vector<unordered_map<U,Info>> dict(33);
  Record stats[127]; int size[127]={},phases=0;
  while(getline(f,s)){
    replace(s.begin(),s.end(),',',' ');
    stringstream line(s);int i,n,t,k;string st;line>>i>>n>>t>>k>>st;
    U x=0;for(int j=0;j<n;j++)x|=U(st[j]-48)<<j;
    size[i]=n;dict[n][x]={i,following(x,n)};phases++;
  }
  assert(phases==30202);
  vector<vector<Track>> track(33,vector<Track>(D+1));
  vector<U>r((M*7+200)/64+5,0),b(r);
  r[0]=1;
  vector<Query> hits;
  long long pre=0,total=0;
  for(int t=0;t<=M*7+3;t++){
    int m=t/7,w=4*m-4;
    if(t%7==0&&m>=2){
      hits.clear();
      for(int d=0;d<=D;d+=2)for(int n=2;n<=32;n+=2){
        if(dict[n].empty())continue;
        auto &q=track[n][d];int x=w-d-2*n;
        if(x<0)continue;
        total++;
        __uint128_t y=0;
        int i=x-3;
        if(i<0){
          for(int z=0;z<2*n+6;z++)y|=__uint128_t(get(r,abs(i+z))&1)<<z;
        } else y=(__uint128_t(get(r,i+64))<<64)|get(r,i);
        for(int j=0;j<3;j++){
          auto left=y,c=y>>1,right=y>>2;
          y=((left^right)&c)|~(left|c|right);
        }
        U v=(U)y,mask=(U(1)<<n)-1,u=v&mask;
        auto it=dict[n].find(u);
        if(it==dict[n].end()){q.t=0; continue;}
        int id=it->second.id;
        auto &a=stats[id];a.once++;
        if(((v>>n)&mask)!=u){q.t=0; continue;}
        hits.push_back({x,n,u});
        pre++;a.twice++;a.atWall+=d==0;
        if(a.first==-1){a.first=m;a.gap=d;}
        q.t=(q.t && q.want==u)?q.t+1:1;
        q.want=it->second.next;
        if(q.t>a.run){a.run=q.t;a.end=m;a.rgap=d;}
      }
    }
    if(t%7==3&&m>=2){
      assert((r[0]&1)==(1-(t&1)) && (get(r,w)&63)==1);
      for(auto [x,n,u]:hits){
        U mask=(U(1)<<n)-1;
        assert((get(r,x)&mask)==u && (get(r,x+n)&mask)==u);
        if(x>=n && (get(r,x-n)&mask)==u)stats[dict[n].at(u).id].thrice++;
      }
    }
    int h=(t+1)/64;
    r[h+1]=(t&1)?~U(0):0;
    U *a=r.data(),*z=b.data();
    for(int i=0;i<=h;i++){
      U c=a[i],l=(c<<1)|(i==0?((c>>1)&1):(a[i-1]>>63)),rr=(c>>1)|(a[i+1]<<63);
      z[i]=((l^rr)&c)|~(l|rr|c);
    }
    b[h+1]=(t&1)?0:~U(0);r.swap(b);
  }
  cerr<<"M="<<M<<" gap="<<D<<" trials="<<total<<" two_copies="<<pre<<"\n";
  cout<<"id,n,inner_unit,two,three,two_gap0,first_m,gap,max_run,last_m,run_gap\n";
  for(int i=1;i<=126;i++){
    auto a=stats[i];
    cout<<i<<","<<size[i]<<","<<a.once<<","<<a.twice<<","<<a.thrice<<","<<a.atWall<<","<<a.first<<","<<a.gap<<","<<a.run<<","<<a.end<<","<<a.rgap<<"\n";
  }
}
