#include <fstream>
#include <sstream>
#define main shifted_experiment
#include "five_shifts_walk.cpp"
#undef main
int main(){
 ifstream f("sample.txt"); string a;
 while(getline(f,a)&&a!="#7"){}
 const char *rows[]={"01 36 8 24579 AB","026 4 89 37A 15B","035 14 678 2A 9B"};
 for(int i=0;i<10;i++){
    if(i<7)getline(f,a);else a=rows[i-7];
    stringstream parts(a); string block; int j=0;
    while(parts>>block){for(char c:block)P[i][j]|=1<<string("0123456789AB").find(c);j++;}
 }
 if(!t.unique(P,7))throw runtime_error("heavy");
 for(int i=7;i<10;i++)for(int j=7;j<i;j++)if(!connected(P[i],P[j]))throw runtime_error("disconnected");
 for(int i=7;i<10;i++){
    int ok=0,ok5=0;
    for(int mask=0;mask<128;mask++)if(__builtin_popcount(mask)==4||__builtin_popcount(mask)==5){
      Sys H{};int n=0;for(int j=0;j<7;j++)if(mask>>j&1)H[n++]=P[j];
      H[n]=P[i];if(t.unique(H,n+1)){if(n==4)ok++;else ok5++;}
    }
    cout<<i-6<<" "<<ok<<"/35 "<<ok5<<"/21"<<endl;
 }
}
