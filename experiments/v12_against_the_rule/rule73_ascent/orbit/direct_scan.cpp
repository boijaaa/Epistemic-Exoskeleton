// Independent ECA scan of the positive half of [-t,t] using black bits.
// Only even sites can be isolated black. Match 4 gaps directly across 49 cells.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(int argc,char**argv){
    int N=argc>1?atoi(argv[1]):600000;
    vector<U>a(N/64+10),b(a.size());a[0]=1;
    map<int,array<long long,3>> M;
    for(int t=0;t<=N;t++){
        int lim=t/64;U bg=t%2?~U(0):0;
        for(int i=1;i<=3;i++)a[lim+i]=bg;
        // Include the next full word, since the frontier can move one site per update.
        for(int i=0;i<=lim+1;i++){
            U m=a[i],right=a[i+1];
            U l=(m<<1)|((i?a[i-1]>>63:(m>>1)&1));
            U r=(m>>1)|(right<<63);
            b[i]=(m&(l^r))|~(m|l|r);
            if(m==0 || m==~U(0))continue;
            U has=m&(m>>12|right<<52)&(m>>24|right<<40)&(m>>36|right<<28)&(m>>48|right<<16);
            // Discard odd starts and any start followed immediately by black.
            has&=0x5555555555555555ULL&~r;
            has&=~(m>>2|right<<62)&~(m>>3|right<<61)&~(m>>4|right<<60);
            for(;has;has&=has-1){
                int x=64*i+__builtin_ctzll(has);
                auto bit=[&](int j){return (a[j/64]>>(j%64))&1;};
                int k=0;
                for(int h=x;h+12<=t;h+=12){
                    bool ok=bit(h+12);
                    for(int j=1;j<12 && ok;j++)if(bit(h+j))ok=false;
                    if(!ok)break;
                    k++;
                }
                if(k>=4){
                    auto& z=M[k];if(!z[0]){z[1]=t;z[2]=x;}z[0]++;
                }
            }
        }

        a.swap(b);
    }
    cout<<"N "<<N<<"\n# exact_right_gaps starts first_t first_x\n";
    for(auto [k,v]:M)cout<<k<<" "<<v[0]<<" "<<v[1]<<" "<<v[2]<<endl;
}
