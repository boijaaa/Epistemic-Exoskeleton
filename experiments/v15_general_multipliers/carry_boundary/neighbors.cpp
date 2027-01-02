// Two restricted obstructions at base 12, multiplier 10.
// Compile with g++ -std=c++17 -O3 -march=native neighbors.cpp -o neighbors
// Source layouts come from strips.family(11,10) and strips.family(13,10).
// Enumeration, connectedness and unique naming tests adapted from
// boijaaa/Epistemic-Exoskeleton/experiments/v15_general_multipliers/times_10/core12.cpp
// A global row relabeling or a shared permutation of digits preserves uniqueness.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Bits=uint64_t;
using Row=array<Mask,6>;          // bit i denotes digit i, digit 0 anchors block 0
constexpr Mask all=4095;
// Restricted-growth strings generate each set partition once.
void enumerate(int i,int k,int h,Row &tmp,vector<Row> &out) {
    if(k+12-i<h) return;
    if(i==12) {
        Row row=tmp;
        for(int j=2;j<h;j++)
            for(int t=j;t>1 && row[t]<row[t-1];t--) swap(row[t],row[t-1]);
        out.push_back(row);
        return;
    }
    for(int t=0;t<k+(k<h);t++) {
        tmp[t]|=1u<<i;
        enumerate(i+1,k+(t==k),h,tmp,out);
        tmp[t]^=1u<<i;
    }
}

// A disconnected pair admits a swap of names away from digit zero.
bool connected(const Row &a,const Row &b) {
    Mask seen=1;
    while(true) {
        Mask old=seen;
        for(auto g:a) if(g&seen) seen|=g;
        for(auto g:b) if(g&seen) seen|=g;
        if(seen==all) return true;
        if(old==seen) return false;
    }
}

// Exact cover. Each unanchored block must have one name; each name must
// occupy every digit once. A state records the still available blocks.
struct State {
    Bits avail[10],rem;
    Mask need[10];
};
struct Test {
    int m,owner[54];
    Mask group[54];
    Bits contain[12],conflict[54],own[10];
    bool alternative(const State &s,bool moved) const {
        if(!s.rem) return moved;
        int least=100,y=-1;
        Bits choices=0;
        for(int c=0;c<m && least>1;c++) {
            for(Mask p=s.need[c];p;p&=p-1) {
                Bits v=s.avail[c]&contain[__builtin_ctz(p)];
                int d=__builtin_popcountll(v);
                if(d==0) return false;
                if(d<least) {
                    least=d; choices=v; y=c;
                    if(d==1) break;
                }
            }
        }
        if(y<0) return false;
        Bits expected=choices&own[y],other=choices^expected;
        while(other|expected) {
            Bits q=other?(other&-other):expected;
            other&=~q; expected&=~q;
            int i=__builtin_ctzll(q);
            State t=s;
            t.rem&=~q;
            Bits covered=0;
            for(int c=0;c<m;c++) {
                t.avail[c]&=~q;
                if(c==y) t.avail[c]&=~conflict[i];
                covered|=t.avail[c];
            }
            if(covered!=t.rem) continue;
            t.need[y]^=group[i];
            if(alternative(t,moved||owner[i]!=y)) return true;
        }
        return false;
    }
    bool unique(const array<Row,10> &rows,int count) {
        m=count;
        int n=0;
        fill_n(contain,12,0);
        State s{};
        for(int i=0;i<m;i++) {
            s.need[i]=all^rows[i][0];
            own[i]=0;
            for(int j=1;j<6;j++) {
                Mask g=rows[i][j];
                if(!g) continue;
                owner[n]=i;
                group[n]=g;
                Bits bit=1ull<<n;
                own[i]|=bit;
                for(Mask p=g;p;p&=p-1) contain[__builtin_ctz(p)]|=bit;
                n++;
            }
        }
        s.rem=(1ull<<n)-1;
        for(int i=0;i<n;i++) {
            conflict[i]=0;
            for(Mask p=group[i];p;p&=p-1) conflict[i]|=contain[__builtin_ctz(p)];
        }
        for(int i=0;i<m;i++) {
            s.avail[i]=s.rem;
            for(Mask p=rows[i][0];p;p&=p-1) s.avail[i]&=~contain[__builtin_ctz(p)];
        }
        return !alternative(s,false);
    }
};

array<Row,10> rows;
Test test;
bool extend(const Row &p,int d) {
    for(int i=d-1;i>=0;i--) if(!connected(rows[i],p)) return false;
    rows[d]=p;
    return test.unique(rows,d+1);
}

const Row base11[10]={
{6,24,96,384,1536,1},
{34,8,128,512,1365},
{12,48,192,768,2,1025},
{36,144,576,10,1281},
{132,528,1034,32,321},
{516,130,56,1345},
{68,16,256,1024,683},
{18,72,288,1152,4,513},
{66,264,1056,20,641},
{258,1032,532,64,161}};
const array<Mask,7> base13[10]={
{6,24,96,384,1536,6144,1},
{34,8,128,512,2048,5461},
{12,48,192,768,3072,2,4097},
{36,144,576,2304,10,5121},
{132,528,2112,4106,32,1281},
{516,2064,130,104,5377},
{68,16,256,1024,4096,2731},
{18,72,288,1152,4608,4,2049},
{66,264,1056,4224,20,2561},
{258,1032,4128,2068,64,641},
};

// Maximal number of unchanged projected rows that have <= 6 blocks and unique naming.
void from13() {
    const int expected[]={5,4,4,4,5,3,4,5,5,5,5,4,5};
    for(int x=0;x<13;x++) {
        vector<Row> projected;
        int singleton=0;
        for(auto &old:base13) {
            vector<Mask> digits;
            for(Mask p:old) {
                if(p==(1u<<x)) singleton++;
                Mask q=(p&((1u<<x)-1))|((p>>(x+1))<<x);
                if(q) digits.push_back(q);
            }
            if(digits.size()>6) continue;
            Row p{};
            copy(digits.begin(),digits.end(),p.begin());
            for(int i=1;i<6;i++) if(p[i]&1) swap(p[i],p[0]);
            projected.push_back(p);
        }
        int best=0;
        for(size_t mask=1;mask<(1u<<projected.size());mask++){
            int count=0;
            for(size_t i=0;i<projected.size();i++) if(mask>>i&1){
                if(!extend(projected[i],count)) break;
                best=max(best,++count);
            }
        }
        cout<<"delete "<<x<<", max unchanged "<<best<<endl;
        if(singleton!=1 || best!=expected[x]) throw runtime_error("Unexpected projection");
    }
}

vector<Row> candidates[10];
array<int,7> order11;
bool hasCore(int d) {
    if(d==7) return true;
    for(auto &p:candidates[order11[d]])
        if(extend(p,d)&&hasCore(d+1)) return true;
    return false;
}

void from11() {
    vector<Row> six;
    Row tmp{};
    enumerate(0,0,6,tmp,six);
    if(six.size()!=1323652) throw runtime_error("S(12,6)");
    const int expected[]={6,193,6,43,49,306,193,6,43,49};
    int required=0;
    for(int i=0;i<10;i++) {
        if(count(base11[i].begin(),base11[i].end(),0)==0) required|=1<<i;
        for(const auto &p:six){
            bool ok=true;
            for(Mask group:p){
                group&=2047; // remove the new digit
                bool contained=false;
                for(Mask old:base11[i]) if((group&old)==group) contained=true;
                if(!contained){ok=false;break;}
            }
            if(ok) candidates[i].push_back(p);
        }
        cout<<"row "<<i<<", eligible "<<candidates[i].size()<<endl;
        if(candidates[i].size()!=size_t(expected[i]))throw runtime_error("Unexpected count");
    }
    int checked=0;
    for(int mask=0;mask<1024;mask++) if(__builtin_popcount(mask)==7&&(mask&required)==required){
        int n=0;
        for(int i=0;i<10;i++) if(mask>>i&1) order11[n++]=i;
        sort(order11.begin(),order11.end(),[](int a,int b){
            return candidates[a].size()<candidates[b].size();
        });
        if(hasCore(0)) throw runtime_error("Unique seven-row core found");
        cout<<"mask "<<mask<<", no core"<<endl;
        checked++;
    }
    if(checked!=35) throw runtime_error("Unexpected number of masks");
}
int main() {
    from13();
    from11();
    cout<<"PASS: both restricted obstructions verified"<<endl;
}
