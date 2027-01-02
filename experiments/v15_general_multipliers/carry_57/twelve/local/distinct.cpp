// Canonical comparison with the earlier 3,204 and 499 cores.
#include <fstream>
#include <sstream>
#define ONLY_CLOSURE
#define main shifted_experiment
#include "five_shifts_walk.cpp"
#undef main
using Core=Multi<7>;
vector<Core> read_all(const char *path){
    ifstream input(path); if(!input)throw runtime_error("missing file");
    vector<Core> output;
    int i=0,n=0;string s;
    while(getline(input,s)){
       if(!s.size())continue;
       if(s.front()!='#')throw invalid_argument("missing case number");
       i++;P={};
       for(int j=0;j<7;j++){
          if(!getline(input,s))throw invalid_argument("short file");
          stringstream row(s);string xs;
          M seen=0;int k=0;
          while(row>>xs){
             if(k>=6)throw invalid_argument("too many blocks");
             for(auto a:xs){
                auto x=string("0123456789AB").find(a);
                if(x>=12||seen&(1<<x))throw invalid_argument("bad position");
                seen|=1<<x;P[j][k]|=1<<x;
             }
             if(P[j][k]&1)swap(P[j][k],P[j][0]);
             k++;
          }
          if(seen!=4095||k!=6)throw invalid_argument("bad partition");
       }

       Core c;copy_n(P.begin(),7,c.begin());
       output.push_back(canonize(c));
    }
    return output;
}
int main(){
 char *args[]={nullptr}; shifted_experiment(1,args);
 auto existing=read_all("extra.txt");
 set<Core> known(existing.begin(),existing.end());
 if(known.size()!=3204||done.size()!=499)throw runtime_error("reference set");
 int overlap=0;for(auto &c:known)overlap+=done.count(c); cout<<"overlap 3204 and 499 "<<overlap<<endl;
 auto fresh=read_all("sample.txt");
 set<Core> fresh_set;
 int common=0;
 for(int i=0;i<fresh.size();i++){
    auto &c=fresh[i];
    if(known.count(c))throw runtime_error("old case");
    if(!fresh_set.insert(c).second)throw runtime_error("repeated case");
    if(done.count(c)){cout<<"repeat "<<i+1<<endl;common++;}
 }
 cout<<"union "<<known.size()+done.size()+fresh.size()-common-overlap<<endl;
 cout<<"checked "<<fresh.size()<<" in older 3204 0 in shifts "<<common<<" new "<<fresh.size()-common<<endl;
}
