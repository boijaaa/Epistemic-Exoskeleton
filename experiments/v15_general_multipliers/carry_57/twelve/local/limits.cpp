// Evaluate individual seven-row systems via the six-, seven- and eight-row tests.
// Each system in the input has a # line, then seven lines of six blocks.
#include <sstream>
#define main shifted_experiment
#include "five_shifts_walk.cpp"
#undef main
pair<int,int> hit(vector<Row>&z){
 int x=0,y=0;
 if(!z.empty())for(M b:z[0])if(b){
    int k=0;while(k<z.size()&&find(z[k].begin(),z[k].end(),b)!=z[k].end())k++;
    if(k==z.size()){x=b;y=b;break;}
    for(M c:z[k])if(c){
       bool cover=true;for(auto&r:z)if(find(r.begin(),r.end(),b)==r.end()&&find(r.begin(),r.end(),c)==r.end()){cover=false;break;}
       if(cover){x=b;y=c;break;}
    }
    if(x)break;
 }
 return {x,y};
}
int main(int argc,char** argv){
    int stride=argc>1?stoi(argv[1]):1, start=argc>2?stoi(argv[2]):0;
    if(stride<1||start<0||start>=stride)throw invalid_argument("stride/index");
    light.init(5);
    int i=0,n=0;string s;
    while(getline(cin,s)){
       if(!s.size())continue;
       if(s.front()!='#')throw invalid_argument("missing case number");
       i++;P={};
       for(int j=0;j<7;j++){
          if(!getline(cin,s))throw invalid_argument("short file");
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
       if(i!=5 && i!=7 && i!=202 && i!=585 && i!=721)continue;
       if(!t.unique(P,7))throw runtime_error("core not unique");
       sort(P.begin(),P.begin()+7,[](Row a,Row b){return n1(a)<n1(b);});
       swap(P[2],P[6]);swap(P[3],P[5]);
       vector<Row>cs;light.compatible(P,7,cs);
       vector<Row> z;
       for(auto &r:cs){
           Sys H{};H[0]=r;
           for(int j=0;j<7;j++)H[j+1]=P[j];
           if(!t.unique(H,5))continue;

           z.push_back(r);
       }
       cout<<i<<" c "<<cs.size();
       for(int q=4;q<=7;q++){
         vector<Row> OK;
         for(auto&r:z){
           bool ok=true;
           for(int mask=1;mask<=127&&ok;mask++)if(__builtin_popcount(mask)==q){
             Sys X{};int m=0;
             for(int k=0;k<7;k++)if(mask>>k&1)X[m++]=P[k];
             X[m]=r;
             if(!t.unique(X,m+1))ok=false;
           }
           if(ok)OK.push_back(r);
         }
         if(q==4 && !hit(OK).first){
            cerr<<"case "<<i<<" q4 rows "<<OK.size()<<endl;
            for(auto &r:OK)cerr<<sr(r)<<endl;
         }
         if(q==7 && OK.size()!=z.size()){
            cerr<<"case "<<i<<" q6 only"<<endl;
            for(auto &r:z)if(find(OK.begin(),OK.end(),r)==OK.end())cerr<<sr(r)<<endl;
         }
         z.swap(OK);
         auto h=hit(z);cout<<" q"<<q<<" "<<z.size()<<" "<<h.first<<" "<<h.second;
       }
       cout<<endl;
    }
}
