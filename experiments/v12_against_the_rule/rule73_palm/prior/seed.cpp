// Single seed, no periodic boundary. Track all simultaneous fires in low 64 bits. The last partial word has unused bits.
#include <iostream>
#include <vector>
#include <cstdint>
#include <stdexcept>
using namespace std;
using U=uint64_t;
int main(){
 const int T=1450000,w=T/2+68, size=(w+63)/64;
 vector<U> f(size+1,~U(0)),g(size+1,0),J;
 f[0]^=1;g[0]=1;
 int P=0,h=0,k=0,events=0,isolated=0,trigger=0,rec=0,wide=0;
 bool sharp=false;
 vector<int> lengths,gaps,dates;
 for(int t=0;t<=T;t++){
    if((f[0]&1)!=U(t%2))throw runtime_error("center");
    U j=f[0]&(f[0]>>1);
    J.push_back(j);
    if(t && (f[0]&2)){
       if(t%2)k++;
       else h++;
    }
    if(t>=3 && (t&1) && (J[t-3]&2)){
        if(t==3){h=k=0;}
        else{
            int D=t-3;
            int K=k-1; // the just observed odd center arrival begins the next run
            if(K<1||h<1||D-P!=2*(h+K+1))throw runtime_error("lengths");
            int r=0;
            for(;r<62&&t>=3*r&&(J[t-3*r]&(U(1)<<r));r++){}
            if(r==62||r-1!=(2*h+2+(K==1))/3)throw runtime_error("formula");
            if(h==1){
                int count=0;
                for(int v=P;v<D;v++)count+=(J[v]>>2)&1;
                if(count!=abs(K-2))throw runtime_error("J2");
            }
            if(K>=11){
               trigger++;
               cout<<"trigger E="<<P+2*K+4<<" k="<<K<<" h="<<h<<" arrival="<<t<<" R="<<r-1<<"\n";
            }
            dates.push_back(D);lengths.push_back(r-1);gaps.push_back(D-P);
            rec=max(rec,r-1);events++;isolated+=h==1;
            P=D;h=0;k=1;
        }
        if(t==3)k=1;
    }
    U carry=(f[0]>>1)&1;
    for(int i=0;i<(w-t/2+63)/64;i++){
       U a=f[i],b=g[i];U left=(a<<1)|carry,right=(a>>1)|(f[i+1]<<63);
       carry=a>>63;
       f[i]=b;g[i]=~(b|(a&(left^right)));
    }
 }
 for(int i=0;i+2<events;i++)if(gaps[i]==24 && lengths[i]==1 && lengths[i+2]==1){
    sharp=true;
    if(dates[i]!=320236 || dates[i+1]!=320244 || dates[i+2]!=320250 || lengths[i+1]!=1)throw runtime_error("witness");
    cout<<"24 sharp "<<(dates[i]-24)<<" "<<dates[i]<<" "<<dates[i+1]<<" "<<dates[i+2]<<" values "<<lengths[i]<<" "<<lengths[i+1]<<" "<<lengths[i+2]<<"\n";break;}
 for(int i=0;i+2<events;i++)if(gaps[i]>=26){
    wide++;
    if(max(lengths[i],lengths[i+2])<2)throw runtime_error("wide");
 }
 if(!sharp)throw runtime_error("no counterexample at 24");
 cout<<"T="<<T<<" complete="<<events<<" isolated="<<isolated<<" incoming="<<events-isolated
     <<" max_R="<<rec<<" triggers="<<trigger<<" wide_with_two_followups="<<wide<<"\n";
}
