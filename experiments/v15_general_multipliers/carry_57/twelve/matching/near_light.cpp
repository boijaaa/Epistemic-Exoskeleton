// Check each new core with two perfect matchings against all three-row extensions.
#define THREE_MATCHINGS_LIBRARY
#include "three_matchings.cpp"
constexpr int W2=11000;
using CandidateSet2=array<Bits,W2>;
CandidateSet2 ban2[4096];
struct LightSearch2{
 int w;
 map<Row,vector<unsigned char>> compatibility;
 vector<Row>L;
 map<Row,vector<Bits>> extmap;
 map<Row,int> sizemap;
 set<array<Row,5>> seen;
 const Iso &iso;
 int calls=0;
 LightSearch2(int type):iso(types[type]){

    for(auto q:five)if(extend(q,2))L.push_back(q);
    w=(L.size()+63)/64;assert(w<=W2);
    for(int i=0;i<int(L.size());i++){
       Mask masks[16]={};
       for(int j=1;j<16;j++){
         Mask k=masks[j]=masks[j&(j-1)]|L[i][1+__builtin_ctz(j)];
         ban2[k][i/64]|=1ull<<(i%64);
       }
    }
    cout<<"light candidates "<<L.size()<<" "<<cputime()<<endl;
 }
 vector<Bits> exclusion(const Row &p){
    Mask masks[32]={};vector<Bits> b(w);
    for(int j=1;j<32;j++){
      Mask k=masks[j]=masks[j&(j-1)]|p[1+__builtin_ctz(j)];
      for(int i=0;i<w;i++)b[i]|=ban2[k][i];
    }
    return b;
 }
 bool run(array<Row,5> V){
    sort(V.begin(),V.end(),[](Row a,Row b){if(ns(a)!=ns(b))return ns(a)>ns(b);return a<b;});swap(V[0],V[4]);
    for(int j=0;j<5;j++)rows[j+2]=V[j];assert(test.unique(rows,7));
    vector<Bits> b(w);
    for(auto &p:V){
      auto x=exclusion(p);for(int i=0;i<w;i++)b[i]|=x[i];
    }
    if(L.size()%64)b[w-1]|=(~Bits(0))<<(L.size()%64);
    unsigned char* lookup[5];
    for(int j=0;j<5;j++){
      auto &data=compatibility[V[j]];if(data.empty())data.resize(L.size());
      lookup[j]=data.data();
    }
    int cnt=0,c6=0,c7=0;
    vector<Row> ok;
    for(int i=0;i<w;i++)for(Bits z=~b[i];z;z&=z-1){
        int l=64*i+__builtin_ctzll(z); Row q=L[l];
        cnt++;
        bool accept=true;
        rows[2]=q;
        for(int j=0;j<5&&accept;j++){
          unsigned char &state=lookup[j][l];
          if(!state){rows[3]=V[j];state=test.unique(rows,4)?1:2;}
          if(state==2)accept=false;
        }
        if(!accept)continue;
        rows[3]=V[0];rows[4]=V[1];
        if(!test.unique(rows,5))continue;
        rows[3]=V[2];rows[4]=V[3];
        if(!test.unique(rows,5))continue;
        rows[5]=V[4];if(!test.unique(rows,6))continue;c6++;
        rows[3]=V[0];rows[4]=V[1];if(!test.unique(rows,6))continue;
        rows[6]=V[2];if(!test.unique(rows,7))continue;c7++;
        rows[7]=V[3];if(!test.unique(rows,8))continue;
        ok.push_back(q);
    }
    for(int j=0;j<5;j++)rows[j+2]=V[j];
    int n=ok.size();vector<vector<int>> neighbors(n);int edges=0,tris=0;
    for(int i=0;i<n;i++){
        rows[7]=ok[i];
        for(int j=0;j<i;j++)if(extend(ok[j],8)){
           edges++;
           for(int k:neighbors[j])if(binary_search(neighbors[i].begin(),neighbors[i].end(),k)){
              tris++;
              if(extend(ok[k],9)){
                cout<<"WIN"<<endl;
                for(auto &row:rows){for(auto v:row)cout<<v<<" ";cout<<ps(row)<<endl;}
                throw runtime_error("A complete ten-row solution was found");
              }
           }
           neighbors[i].push_back(j);
        }
    }
    cout<<"id "<<++calls<<" inputs "<<cnt<<" c6 "<<c6<<" c7 "<<c7<<" c8 "<<n<<" edges "<<edges<<" tri "<<tris<<" time "<<cputime()<<endl;
    return false;
 }
};
int main(){
 init();LightSearch2 ls(0);
 array<Row,5> V;
 ifstream input("t22.bin",ios::binary);
 int n=0;
 while(input.read((char*)V.data(),sizeof(V))){ n++;ls.run(V); }
 if(n!=846)throw runtime_error("Expected 846 cores");
 cout<<"PASS 846"<<endl;
}
