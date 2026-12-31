// Base 12, multiplier 10, testing only layouts retaining at least four of
// the seven six-block rows of strips.family(12,10), up to common relabelling.
// g++ -std=c++17 -O3 -march=native core12.cpp -o core12
// ./core12           # full enumeration
// ./core12 7         # keep all seven (fast sanity check)
// ./core12 split     # extend seven rows of the base-10 example by splitting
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
using Core=array<Row,7>;
constexpr Mask all=4095;
constexpr Core original={{
    {21,66,264,512,1056,2176}, {5,18,72,288,1152,2560},
    {41,64,132,256,528,3074}, {2049,6,24,96,384,1536},
    {3,12,48,192,768,3072}, {11,36,144,576,1024,2304},
    {1361,2,8,32,644,2048}
}};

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
    Bits avail[9],rem;
    Mask need[9];
};
struct Test {
    int m,owner[54];
    Mask group[54];
    Bits contain[12],conflict[54],own[9];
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
    bool unique(const array<Row,9> &rows,int count) {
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

array<Row,9> rows;
Test test;
bool extend(const Row &p,int d) {
    for(int i=d-1;i>=0;i--) if(!connected(rows[i],p)) return false;
    rows[d]=p;
    return test.unique(rows,d+1);
}

// Four fixed rows. The other three six-block rows form a triangle among
// compatible single extensions. Also check uniqueness of the full triple.
void add_cores(const vector<Row> &six,set<Core> &cores) {
    vector<Row> v;
    for(auto &p:six) if(extend(p,4)) v.push_back(p);
    vector<vector<int>> adj(v.size());
    for(int i=0;i<int(v.size());i++) {
        rows[4]=v[i];
        for(int j=0;j<i;j++) if(extend(v[j],5)) {
            adj[i].push_back(j);
            for(int k:adj[j]) if(binary_search(adj[i].begin(),adj[i].end(),k)) {
                if(!extend(v[k],6)) continue;
                Core q;
                copy_n(rows.begin(),7,q.begin());
                sort(q.begin(),q.end());
                cores.insert(q);
            }
        }
    }
}

// Non-uniqueness of any subset suffices to reject the entire layout.
// Precheck six of the seven rows to discard most candidate extensions.
void check_core(const Core &q,const vector<Row> &five,int fixed) {
    copy(q.begin(),q.end(),rows.begin());
    vector<Row> v;
    for(auto &p:five) {
        if(!connected(q[6],p)) continue;
        if(!extend(p,6)) continue;
        rows[6]=q[6]; rows[7]=p;
        if(test.unique(rows,8)) v.push_back(p);
    }
    rows[6]=q[6];
    vector<vector<int>> adj(v.size());
    int edges=0;
    for(int i=0;i<int(v.size());i++) {
        rows[7]=v[i];
        for(int j=0;j<i;j++) if(extend(v[j],8)) {
            edges++;
            adj[i].push_back(j);
            for(int k:adj[j]) if(binary_search(adj[i].begin(),adj[i].end(),k))
                throw runtime_error("Triangle found. Further checks required.");
        }
    }
    if(fixed==7) {
        cout<<"unchanged core: "<<v.size()<<" vertices, "<<edges<<" edges\n";
        int parts[2]={};
        for(int i=0;i<int(v.size());i++) {
            int degree=adj[i].size();
            for(int j=i+1;j<int(v.size());j++)
                degree+=binary_search(adj[j].begin(),adj[j].end(),i);
            if(degree!=3&&degree!=16) throw runtime_error("Unexpected degree");
            parts[degree==3]++;
        }
        if(parts[0]!=3||parts[1]!=16) throw runtime_error("Unexpected graph");
        // No triangle: the neighbours of a degree-16 vertex are independent.
        // Each has degree >=3 and there are only three other vertices.
        cout<<"K(16,3) confirmed\n";
    }
}

// Seven five-block rows reconstructed from verify.py (in carry order).
constexpr Core decimal_rows={{
    {5,18,72,288,640}, {41,132,16,64,770}, {513,6,24,96,384},
    {3,12,48,192,768}, {11,36,144,576,256}, {337,2,8,512,164},
    {533,66,264,32,128}
}};

// Insert two new digits by replacing one block S per row by
// (A union {10}) and ((S minus A) union {11}), including A empty or S.
void try_splits(int d,array<int,7> &counts) {
    for(int j=0;j<5;j++) {
        auto p=decimal_rows[d];
        Mask both=p[j];
        for(Mask a=both;;a=(a-1)&both) {
            p=decimal_rows[d];
            p[j]=a|1024;
            p[5]=(both^a)|2048;
            if(!(p[0]&1)) swap(p[0],p[5]);
            if(extend(p,d)) {
                counts[d]++;
                if(d<6) try_splits(d+1,counts);
            }
            if(!a) break;
        }
    }
}

int main(int argc,char**argv) {
    if(argc==2 && string(argv[1])=="split") {
        array<int,7> counts{};
        try_splits(0,counts);
        for(int i=0;i<7;i++) cout<<i+1<<" rows: "<<counts[i]<<" unique prefixes\n";
        if(counts[6]) throw runtime_error("Split found");
        cout<<"PASS: no split of all seven rows\n";
        return 0;
    }
    int keep=argc>1?stoi(argv[1]):4;
    if(keep!=4&&keep!=7) throw runtime_error("Use 4 or 7");
    int batch=argc>2?stoi(argv[2]):0, batches=argc>3?stoi(argv[3]):1;
    if(batch<0||batch>=batches) throw runtime_error("Invalid batch");
    set<Core> cores;
    Row tmp{};
    vector<Row> five;
    enumerate(0,0,5,tmp,five);
    if(five.size()!=1379400) throw runtime_error("S(12,5)");
    if(keep==7) {
        Core q=original;
        sort(q.begin(),q.end());
        cores.insert(q);
    } else {
        vector<Row> six;
        enumerate(0,0,6,tmp,six);
        if(six.size()!=1323652) throw runtime_error("S(12,6)");
        for(int mask=0;mask<128;mask++) if(__builtin_popcount(mask)==4) {
            int d=0;
            for(int i=0;i<7;i++) if(mask>>i&1) rows[d++]=original[i];
            add_cores(six,cores);
        }
    }
    array<int,8> hist{};
    int id=0,checked=0;
    for(auto &q:cores) {
        int fixed=0;
        for(auto &p:q) fixed+=count(original.begin(),original.end(),p);
        hist[fixed]++;
        if(id++%batches==batch) { check_core(q,five,fixed); checked++; }
    }
    for(int i=keep;i<=7;i++) cout<<"retained "<<i<<": "<<hist[i]<<" cores\n";
    if(hist[7]!=1 || (keep==4 && (hist[4]!=532||hist[5]!=78||hist[6]!=7)))
        throw runtime_error("Unexpected counts");
    cout<<"PASS: batch "<<batch<<"/"<<batches<<", no triangle in "<<checked<<" extension graphs\n";
}
