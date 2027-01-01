#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
U mask(int d){return (U(1)<<d)-1;}
U step(U z){return ~(z|(z>>1)|(z>>2))|((z>>1)&(z^(z>>2)));}
int main(int argc, char**argv){
assert(argc==2); int d=atoi(argv[1]);assert(6<=d&&d<=54);
string s(501,'0');s[250]='1';U first[100]={};
for(int t=0;t<121;t++){
    if(t%7==3){
        int m=t/7; int j=250-t+4*m-4;
        for(int i=1;i<=d;i++)first[m]|=U(s[j-i]=='1')<<(i-1);
    }
    string z;for(int j=0;j+2<s.size();j++)z+=char('0'+(73>>(4*(s[j]-48)+2*(s[j+1]-48)+s[j+2]-48)&1));
    s=z;
}
unordered_map<U,unsigned> lookup; vector<U> node;vector<int> start,adj; if(d==54){lookup.reserve(42000000); node.reserve(42000000);start.reserve(42000000);adj.reserve(140000000);}else if(d==52){lookup.reserve(25000000); node.reserve(25000000);start.reserve(25000000);adj.reserve(75000000);}
auto add=[&](U a){
    auto res=lookup.emplace(a,node.size());if(res.second)node.push_back(a);
    return res.first->second;};
for(int i=0;i<=4;i++)add(first[i]);
for(size_t k=0;k<node.size();k++){
    U y=node[k];
    start.push_back(adj.size());
    int a=-1;
    for(int p=0;p<8;p++){
        U z=y|U(p)<<d;
        if((z&0x5555555555555555ULL)&~((z<<1|1)&(z>>1|U(1)<<(d+2))))continue;
        U v=z<<11|0b10000000101;
        U top=z>>39;
        for(int s=0;s<7;s++){v=step(v);top=step(top);}
        // first block covers 50 low bits. next starts at input bit 50.
        v=(v&mask(50))|(top<<50);
        int i=add(v&mask(d)); if(i!=a)adj.push_back(i); a=i;
    }
    assert(start.back()<adj.size());
}
start.push_back(adj.size());
for(int i=0;i<4;i++) {
    int u=lookup.at(first[i]),v=lookup.at(first[i+1]);
    assert(find(adj.begin()+start[u],adj.begin()+start[u+1],v)!=adj.begin()+start[u+1]);
}
lookup.clear();cerr<<d<<" nodes "<<node.size()<<" edges "<<adj.size()<<endl;

vector<uint8_t> lo(node.size()),hi(node.size()),a(node.size()),b(node.size());
for(int step=1;step<=144;step++){
  int L=1000,H=-1;
  for(unsigned i=0;i<node.size();i++){
    int m=1000,M=-1;
    for(int j=start[i];j<start[i+1];j++){ m=min(m,(int)lo[adj[j]]);M=max(M,(int)hi[adj[j]]);}
    a[i]=m+(node[i]&1); b[i]=M+(node[i]&1);
    L=min(L,(int)a[i]); H=max(H,(int)b[i]);
  }
  lo.swap(a);hi.swap(b);
  cout<<step<<","<<L<<","<<H<<endl;
}
}
