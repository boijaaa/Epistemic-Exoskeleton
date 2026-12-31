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
        bool y[23]; unsigned rows[23];
        string S;
        for(int j=0;j<=22;j++){
            rows[j]=f; y[j]=f&1;
            if(j==1) for(int i=0;i<9;i++)
                S+=(f>>i&1)?'0':(w>>i&1)?'2':'1';
            unsigned g=~(f|w)&4095u;
            w=f&(((f<<1)|(j&1))^(f>>1));
            f=g;
        }
        if (!y[3] || !y[6])continue;
        int r=0;
        while(r<8 && y[8+2*r])r++;
        int odd=(S[0]=='2');
        int b0=1-odd;
        auto bit=[&](int i,int j) { return (rows[b0+j]>>(3*i)&3)==3; };
        int W=0;
        while(W<3 && bit(W,0)&&!bit(W,1)&&!bit(W,2)&&!bit(W,3)) W++;
        int g=5+odd+2*r;
        // 0,2,0 cannot occur in the original clock row. The isolated
        // central black cell would have to turn white immediately.
        bool invalid=(rows[0]&112)==80 && (rows[1]&32)==0;
        if(r<8 && !invalid) {
            assert(W==(g+4)/9);
            for(int i=0;i<W;i++) {
                int h=g-9*i;
                for(int j=0;j<=h;j++)assert(bit(i,j)==(j==0||j==h));
            }
        }
        if(r==8)assert(W==3);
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
        set<string> pairs; for(auto s:groups[r])pairs.insert(s.substr(0,2));
        for(auto s:pairs)printf(" %s",s.c_str());puts("");
        if(r==4||r==8){
            set<string> words;
            for(auto s:groups[r]) words.insert(s.substr(0,r==4?7:9));
            for(auto s:words)printf("  %s\n",s.c_str());
        }
    }
    // Cases at s-4. Low bit of h = firing of clock p-6 at s-4.
    for(unsigned h:{1u,5u}) {
        int cnt[2][2]={};
        for(int k=0;k<177147;k++){
            unsigned r=0,v=0;int y=0;
            for(int i=0,z=k;i<11;i++,z/=3){
                r|=unsigned(z%3==0)<<i;v|=unsigned(z%3==2)<<i;
            }
            for(int i=0;i<4;i++){
                if(i==1)y=(r&192)==192; // p+1 and p+2 at s-3
                unsigned g=~(r|v);
                v=r&(((r<<1)|((h>>i)&1))^(r>>1));r=g;
            }
            string b;
            for(int i=0;i<7;i++) b+=(r>>i&1)?'0':(v>>i&1)?'2':'1';
            if(b=="2111200")cnt[0][y]++;
            if(b.substr(0,6)=="211121")cnt[1][y]++;
        }
        assert(cnt[0][0]==0 && cnt[1][1]==0 && cnt[0][1] && cnt[1][0]);
        printf("h=%u white (y0,y1) %d %d black (y0,y1) %d %d\n",h,cnt[0][0],cnt[0][1],cnt[1][0],cnt[1][1]);
    }
}
