// Firing traces at clock 1 through time 22 need exactly the first
// twelve clocks as an upper bound. Time 0 here is s-1.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <array>
#include <cassert>
#include <cstdio>
#include <set>
#include <string>
using namespace std;
int main() {
    array<set<string>,9> groups;
    array<int,9> count{}, full{};
    for (int z=0;z<531441;z++) {
        int p=z;
        unsigned f=0, w=0; // bits 0..11 correspond to 1..12
        for(int i=0;i<12;i++,p/=3) {
            if(p%3==0) f |= 1u<<i;
            if(p%3==2) w |= 1u<<i;
        }
        bool y[23];
        string S;
        for(int j=0;j<=22;j++){
            y[j]=f&1;
            if(j==1) for(int i=0;i<9;i++)
                S+=(f>>i&1)?'0':(w>>i&1)?'2':'1';
            unsigned g=~(f|w)&4095u;
            w=f&(((f<<1)|(j&1))^(f>>1));
            f=g;
        }
        if (!y[3] || !y[6])continue;
        int r=0;
        while(r<8 && y[8+2*r])r++;
        count[r]++;
        groups[r].insert(S);
        auto a=S.substr(0,6);
        bool b=a=="001000"||a=="211120";
        full[r]+=b;
        if(r<=3)assert(!b);
        if(r==4)assert((S.substr(0,7)=="2111200"||a=="211121") && b==(S[5]=='0'));
        if(r>=5)assert(b);
        if(r>=8)assert(S=="001000001" || S=="001000002" ||
                        S=="211120211" || S=="211120212");
    }
    for(int r=0;r<=8;r++) {
        assert(count[r]);
        printf("%s%d %d %zu %d\n",r==8?">=":"",r,count[r],groups[r].size(),full[r]);
        if(r==4||r==8){
            set<string> words;
            for(auto s:groups[r]) words.insert(s.substr(0,r==4?7:9));
            for(auto s:words)printf("  %s\n",s.c_str());
        }
    }
}
