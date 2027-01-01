// Independent Rule 73 update on original cells. Symmetry at cell zero.
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint64_t;
int main(){
 const int T=320254;
 vector<U> x((T+64)/64+4);
 x[0]=1;
 vector<int> times;
 vector<U> small;
 for(int t=0;t<=T;t++){
    small.push_back(x[0]);
    // X_{t}(3) = J_1(t-1). A D-event has an even clock time.
    if(t%2 && t-1>=320212 && t-1<=320250 && (x[0]&8))times.push_back(t-1);
    U carry=(x[0]>>1)&1;
    // Retain the backward dependence cone for cells 0 through 5.
    for(int j=0;j<(T-t+6+63)/64;j++){
       U b=x[j],l=(b<<1)|carry,r=(b>>1)|(x[j+1]<<63);
       x[j]=~(l|b|r)|(b&(l^r));
       carry=b>>63;
    }
 }
 if(times!=vector<int>({320212,320236,320244,320250}))throw runtime_error("D times");
 for(int j=1;j<=3;j++){
    int D=times[j];
    if(!(small[D-2]&2)||!(small[D+1]&8)||!(small[D+4]&2)||(small[D-2]&32))
       throw runtime_error("not a pure bounce");
    cout<<D<<" gap "<<D-times[j-1]<<" bounce"<<endl;
 }
}
