#include "core12.h"
// Read six-row systems. For each, reconstruct every possible seventh heavy row.
set<Multi<6>> seen;
int main(int argc, char**argv){
  int stride=argc>1?stoi(argv[1]):1,offset=argc>2?stoi(argv[2]):0;
  pool.init(6);long long n=0,nt=0,ct=0;
  string s;
  while(getline(cin,s)){
   if(s.size()==0||s[0]!='#')throw 1;
   Multi<6>H{};
   for(auto &r:H){
      getline(cin,s);string a;stringstream q(s);
      int j=0;
      while(q>>a){
        if(j>=6)throw 2;
        for(char c:a)r[j]|=1<<(isdigit(c)?c-'0':c-'A'+10);
        j++;
      }
      if(j!=6||accumulate(r.begin(),r.end(),0)!=4095)throw 3;
   }
   getline(cin,s);
   n++;
   if(!seen.insert(canonize(H)).second)continue;
   if((seen.size()-1)%stride!=offset)continue;
   sort(H.begin(),H.end(),[](Row a,Row b){return n1(a)<n1(b);});
   copy(H.begin(),H.end(),P.begin());
   for(int i=0;i<6;i++)if(!(P[i][0]&1))throw 4;
   if(!t.unique(P,6))throw 5;
   vector<Row>cs;pool.compatible(P,6,cs);
   nt+=cs.size();
   for(auto r:cs)if(good(6,r)){
        ct++;Multi<7>K;copy_n(P.begin(),7,K.begin());push(K);
   }
   if((seen.size()-1)%(stride*100)==offset)cerr<<n<<" seen "<<seen.size()<<" compatible "<<nt<<" extended "<<ct<<" new "<<done.size()<<" t "<<clock()/1e6<<endl;
  }
  cerr<<"end "<<n<<" seen "<<seen.size()<<" compatible "<<nt<<" extended "<<ct<<" new "<<done.size()<<" t "<<clock()/1e6<<endl;
}
