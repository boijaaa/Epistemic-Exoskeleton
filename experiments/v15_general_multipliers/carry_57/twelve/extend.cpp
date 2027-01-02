// Evaluate individual seven-row systems via the same complete extension test.
// Each system in the input has a # line, then seven lines of six blocks.
#include <sstream>
#define main shifted_experiment
#include "shifts/five_shifts_walk.cpp"
#undef main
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
       if((i-1)%stride!=start)continue;
       if(run(i))return 3;
       n++;
    }
    cout<<"checked "<<n<<" vertices "<<vertices<<" edges "<<edges<<" triangles "<<triangles<<endl;
}
