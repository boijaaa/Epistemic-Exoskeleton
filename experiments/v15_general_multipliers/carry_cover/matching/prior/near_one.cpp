// Retain one perfect matching and four other rows. Reject only additions with two further matchings, already covered.
#define THREE_MATCHINGS_LIBRARY
#include "three_matchings.cpp"
using V4=array<Row,4>; using V5=array<Row,5>;
template<size_t N> array<Row,N> normalize(array<Row,N> Q){
 array<Row,N> best;best[0][0]=9000;
 for(int i=0;i<12;i++)for(int d:{1,11}){
    Perm M;for(int j=0;j<12;j++)M[j]=(i+d*j)%12;
    array<Row,N> v;for(int j=0;j<N;j++)v[j]=permute(Q[j],M);
    sort(v.begin(),v.end());best=min(best,v);
 }
 return best;
}
set<V4> constructions;
void collect(int id){
 array<Row,3> P={left_cycle,right_cycle,types[id].rep};
 ifstream in("quick"+to_string(id)+".bin",ios::binary);V4 Q;
 if(!in)throw runtime_error("Missing cores. Run three_matchings for types 0 and 1.");
 int n=0;
 while(in.read((char*)&Q,sizeof(Q))){
   n++;
   for(int r=0;r<3;r++){
    int y=0;Perm M;
    for(int k=0;k<12;k++){
       M[y]=k;
       for(auto group:P[(r+(k&1))%3])if(group&(1u<<y)){ y=__builtin_ctz(group^(1u<<y));break;}
    }
    V4 v;for(int i=0;i<4;i++)v[i]=permute(Q[i],M);
    sort(v.begin(),v.end());constructions.insert(v);
   }
 }
 if(n!=(id==0?424:3))throw runtime_error("Wrong number of input cores");
}
const int BW=20800;
Bits block[4096][BW];
vector<Row> H;
map<Row,vector<unsigned char>> ok4;
int w;

ofstream out;
int step=0;long long cnt=0,n4=0,n5=0,n6=0,n7=0;
void run(V4 V){
 sort(V.begin(),V.end(),[](auto p,auto q){return ns(p)<ns(q);});
 for(int i=0;i<4;i++)rows[i+1]=V[i];
 assert(test.unique(rows,5));
 Bits flags[BW]={};unsigned char* check[4];
 for(int i=0;i<4;i++){
  auto &p=V[i];auto &ok=ok4[p];if(ok.empty())ok.resize(H.size());check[i]=ok.data();
  Mask a[32]={};
  for(int j=1;j<32;j++){
    int x=a[j]=a[j&(j-1)]|p[1+__builtin_ctz(j)];
    for(int z=0;z<w;z++)flags[z]|=block[x][z];
  }
 }
 if(H.size()%64)flags[w-1]|=(~0ULL)<<(H.size()%64);
 vector<Row> possible; for(int i=0;i<w;i++)for(Bits v=~flags[i];v;v&=v-1){
   int idx=64*i+__builtin_ctzll(v); Row p=H[idx];cnt++;
   rows[1]=p;bool ok=true;
   for(int j=0;j<4;j++){
      auto &accept=check[j][idx];
      if(!accept){rows[2]=V[j];accept=test.unique(rows,3)?1:2;}
      if(accept==2){ok=false;break;}
   }
   if(!ok)continue;
   n4++;
   rows[2]=V[0];rows[3]=V[1];
   if(!test.unique(rows,4))continue;
   rows[2]=V[2];rows[3]=V[3];
   if(!test.unique(rows,4))continue;
   rows[4]=V[0];
   if(!test.unique(rows,5))continue;
   n5++;
   rows[5]=V[1];if(!test.unique(rows,6))continue;
   n6++;
   for(auto &q:possible){
      if(ns(p)+ns(q)==0 || !connected(p,q))continue;
      rows[6]=q;if(!test.unique(rows,7))continue;
      n7++;
      array<Row,6> z={V[0],V[1],V[2],V[3],p,q};out.write((char*)&z,sizeof z);
   }
   possible.push_back(p);
 }
 if(step++%20==0){
  out.flush();cout<<step<<" "<<cnt<<" "<<n4<<" "<<n5<<" "<<n6<<" "<<n7<<" time "<<cputime()<<endl;
 }
}
int main(){
 init();out.open("t12wide.bin",ios::binary);
 for(int i=0;i<2;i++)collect(i);
 for(auto p:six)if(extend(p,1))H.push_back(p);
 w=(H.size()+63)/64;assert(w<=BW);
 cout<<"bases "<<constructions.size()<<" heavy "<<H.size()<<endl;
 for(int i=0;i<int(H.size());i++){
   Mask a[32]={};for(int j=1;j<32;j++){
      int x=a[j]=a[j&(j-1)]|H[i][1+__builtin_ctz(j)];
      block[x][i/64]|=1ull<<(i%64);
   }
 }
 for(auto v:constructions){if(ok4.size()>200)ok4.clear();run(v);}
 if(n7)throw runtime_error("A new core was found");cout<<"PASS one matching"<<endl;
}
