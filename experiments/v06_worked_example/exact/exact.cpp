// Exact one-shot identifiability. C++17. This is separate from a point predictor.
// State 0 at entry. Visible work reports right-to-left scan and state after
// each of the eight positions, including the most significant bit.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using u64=uint64_t;
using u16=uint16_t;
using u32=uint32_t;
int ones(u32 x){int z=0;while(x){x&=x-1;z++;}return z;}
struct Stats{
    u64 n=0,unique=0,first=0,whole=0,survivors=0,pass=0,maxscore=0;
    map<int,int> hist;
    void add(int N,u64 viable,u64 fb,u64 score){
        n++;unique+=viable==1;first+=fb;whole+=score;survivors+=viable;
        pass+=score*5>=u64(4*(N-1));maxscore=max(maxscore,score);hist[score]++;
        assert(viable>=1 && fb<u64(N) && score<u64(N));
        if(viable==1)assert(score==u64(N-1));
    }
    void save(ostream& out,ostream& dist,string task,string arm,int N,int H){
        const u64 total=n*(N-1);assert(n==u64(N));
        out<<task<<','<<arm<<','<<H<<','<<n<<','<<N-1<<','<<total<<','<<survivors<<','<<unique<<','
           <<first<<','<<whole<<','<<pass<<','<<maxscore<<','<<double(first)/total<<','
           <<double(whole)/total<<','<<double(pass)/n<<','<<double(unique)/n<<'\n';
        for(auto [hits,freq]:hist)dist<<task<<','<<arm<<','<<hits<<','<<freq<<'\n';
    }
};
template<int B> struct Task{
    static constexpr int A=1<<B,N=1<<(8*B),L=2*A,T=1<<L;
    string name;
    int truth=0,fullMask=0;
    vector<int> target,seen;
    vector<vector<int>> viable;
    vector<vector<int>> byMask;
    ofstream &out,&dist,&trace;
    Task(string n,ofstream& o,ofstream& d,ofstream& r):name(n),target(N),seen(N),
       viable(N),byMask(T),out(o),dist(d),trace(r){
        // B=2: digit has x in bit 1, y in bit 0. B=1: digit is x for 0-x.
        for(int s=0;s<2;s++)for(int j=0;j<A;j++){
            int a=j>>1,b=j&1;int v=(name=="add"?a+b+s:a-b-s);
            int z=name=="add"?v>=2:v<0;
            truth|=z<<(s*A+j);
            fullMask|=(v&1)<<(s*A+j);
        }
        for(int x=0;x<N;x++){
            int a=0,b=0;
            for(int i=0;i<8;i++){
                int j=(x>>(B*i))&(A-1);
                a|=(j>>1)<<i;b|=(j&1)<<i;
            }
            target[x]=(name=="add"?a+b:a-b)&255;
            u32 t=signature(x,truth);
            assert(t);
            for(int i=0;i<L;i++)if(t&(3u<<(2*i)))seen[x]|=1<<i;
            assert(projected(seen[x])==t);
            byMask[seen[x]].push_back(x);
        }
    }
    // Each transition hypothesis g = table + scan direction. A bit (2*s+y)
    // codes the constraint that the output at local input s must be y.
    // A word has signature zero iff its output constraints contradict each other.
    u32 signature(int x,int g)const{
        int state=0; u32 m=0;
        for(int i=0;i<8;i++){
            int p=(g>=T?7-i:i),j=(x>>(B*p))&(A-1);
            int s=state*A+j,y=(target[x]>>p)&1;
            int u=2*s+y;
            if(m&(1u<<(u^1)))return 0;
            m|=1u<<u;
            state=(g>>s)&1;
        }
        return m;
    }
    u32 projected(int m)const{
        u32 r=0;for(int i=0;i<L;i++)if(m>>i&1)r|=1u<<(2*i+((fullMask>>i)&1));
        return r;
    }
    int direct(int x,int g,int f)const{
        int s=0,v=0;
        for(int i=0;i<8;i++){
            int p=g>=T?7-i:i;
            int local=s*A+((x>>(p*B))&(A-1));
            v|=((f>>local)&1)<<p;
            s=(g>>local)&1;
        }
        return v;
    }
    void run(){
        vector<vector<u16>> sig(2*T,vector<u16>(N));
        for(int g=0;g<2*T;g++)for(int x=0;x<N;x++){
            u32 m=sig[g][x]=signature(x,g);
            if(m)viable[x].push_back(g);
        }
        Stats raw,dir,work;
        int complete=0;
        for(int group=0;group<T;group++){
            if(byMask[group].empty())continue;
            vector<int> candidates;
            for(int m=group;m;m=(m-1)&group)
                candidates.insert(candidates.end(),byMask[m].begin(),byMask[m].end());
            trace<<name<<','<<group<<','<<ones(group)<<','<<byMask[group].size()<<','<<candidates.size()-1<<','<<(1u<<(2*(L-ones(group))))<<'\n';
            for(int x:byMask[group]){
                int scores[2]={},starts[2]={};u64 count[2]={};
                // Start with the known reference transition. Full working fixes
                // its seen entries. Without work, other transition tables survive.
                int wscore=int(candidates.size())-1;
                int wfirst=ones(group&((1<<A)-1))*(N/A)-1;
                int wcount=1<<(2*(L-ones(group)));
                work.add(N,wcount,wfirst,wscore);
                if(wscore==N-1)complete++;
                vector<int> remaining=candidates;
                u32 init=(1<<A)-1;
                for(int branch=0;branch<2;branch++){
                    for(int g:viable[x]){
                        if((g>=T)!=branch)continue;
                        auto& signs=sig[g];
                        const u32 m=signs[x];
                        count[branch]+=1u<<(L-ones(m));
                        if(branch==1)init=0;
                        else for(int j=0;j<A;j++)if(!(m&(1u<<(2*j+((fullMask>>j)&1)))))init&=~(1u<<j);
                        if(remaining.size()==1)continue;
                        // A held-out word is forced by this g iff each of its
                        // output constraints is already in the training signature.
                        int k=0;for(int z:remaining){
                            u32 must=signs[z];
                            if(must && !(must&~m))remaining[k++]=z;
                        }
                        remaining.resize(k);
                    }
                    scores[branch]=int(remaining.size())-1;
                    starts[branch]=ones(init)*(N/A)-((init>>(x&(A-1)))&1);
                }
                dir.add(N,count[0],starts[0],scores[0]);
                raw.add(N,count[0]+count[1],starts[1],scores[1]);
                assert(scores[1]<=scores[0] && scores[0]<=wscore);
                assert(starts[1]<=starts[0] && starts[0]<=wfirst);
                // Independently check signatures by full enumeration of local
                // output tables on a subset of example / test words.
                if((B==1 || x%4093==0)){
                    int good=0;
                    for(int g=0;g<2*T;g++)for(int f=0;f<T;f++){
                        bool ok=direct(x,g,f)==target[x];
                        assert(ok==(sig[g][x] && !(sig[g][x]&~projected_for(f))));
                        good+=ok;
                    }
                    assert(good==int(count[0]+count[1]));
                }
            }
        }
        raw.save(out,dist,name,"answer",N,2*T*T);
        dir.save(out,dist,name,"direction",N,2*T*T);
        work.save(out,dist,name,"trace",N,2*T*T);
        assert(complete==int(work.unique));
    }
    u32 projected_for(int f)const{
        u32 r=0;for(int i=0;i<L;i++)r|=1u<<(2*i+((f>>i)&1));return r;
    }
};
int main(){
    ofstream out("exact.csv"),dist("distribution.csv"),trace("coverage.csv");
    out<<setprecision(13)<<"task,arm,hypotheses,examples,tests_per_example,pairs,sum_survivors,unique_examples,first_fixed,whole_fixed,ge80_examples,best_whole,first_rate,whole_rate,ge80_rate,unique_rate\n";
    dist<<"task,arm,whole_fixed,examples\n";
    trace<<"task,coverage_mask,distinct_local_inputs,examples,whole_fixed,survivors\n";
    Task<2>("add",out,dist,trace).run();out.flush();
    Task<2>("sub",out,dist,trace).run();out.flush();
    Task<1>("neg",out,dist,trace).run();
    return (!out||!dist||!trace);
}
