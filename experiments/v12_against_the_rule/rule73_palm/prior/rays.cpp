// Check center arrivals in two prescribed infinite periodic tails, not the seed.
// C++17. LSB is clock zero. Fires at t and t+1 specify the state at t.
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint64_t;
void test(string tail,int T){
    const int w=T/2+3, words=(w+63)/64;
    vector<U> f(words+1,0),g(words+1,0);
    for(int i=0;i<w;i++){
        int c=(i<2?0:(i==2?1:tail[(i-3)%6]-'0'));
        f[i/64]|=U(c==0)<<(i%64);
        g[i/64]|=U(c==1)<<(i%64);
    }
    vector<U> head;
    for(int t=0;t<=T;t++){
        head.push_back(f[0]);
        if((f[0]&1)!=U(t%2==0))throw runtime_error("center");
        // The valid prefix loses one clock every two ticks. Keep the
        // final partial word, whose high bits cannot reach the witnesses.
        U carry=(f[0]>>1)&1;
        for(int j=0;j<(w-t/2+63)/64;j++){
            U x=f[j], y=f[j+1],z=g[j];
            U left=(x<<1)|carry, right=(x>>1)|(y<<63);
            carry=x>>63;
            f[j]=z;
            g[j]=~(z|(x&(left^right)));
        }
    }
    // At t=T-3i we require i+2 clocks. w-floor(t/2) is sufficient.
    for(int i=0;i<=15;i++){
        int t=T-3*i;
        if(w-t/2<i+2 || ((head[t]>>i)&3)!=3)throw runtime_error("missing pair");
    }
    cout<<tail<<" "<<T<<" "<<w<<" "<<3*w-6<<" : 16 pairs verified"<<endl;
}
int main(){
    test("100221",138532);
    test("221100",706462);
}
