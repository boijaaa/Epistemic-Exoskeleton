#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Sample { U c,w; };
struct Item {U c,w; int i;};
int main(int argc,char**argv){
    ifstream in(argc>1?argv[1]:"bits.bin",ios::binary);
    vector<Sample>s(32);
    Sample a;
    while(in.read((char*)&a,sizeof a))s.push_back(a);
    int M=s.size()-1;
    assert(M>=1000);
    cout<<"width,center_pairs,wall_pairs,both_pairs,both_and_middle_wall\n";
    for(int k:{12,16,20,24,28,32,40,48,56,64}){
        U mc=~U(0)>>(64-k),mw=~U(0)<<(64-k);
        cout<<k;
        for(int mode=0;mode<3;mode++){
            U ct=0,mid=0;
            vector<Item>v;
            for(int r=0;r<8;r++){
                v.clear();
                for(int i=32+r;i<=M;i+=8)v.push_back({mode==1?0:s[i].c&mc,mode==0?0:s[i].w&mw,i});
                sort(v.begin(),v.end(),[](auto&x,auto&y){return tie(x.c,x.w,x.i)<tie(y.c,y.w,y.i);});
                int start=0,j=0;
                for(int i=0;i<(int)v.size();i++){
                    if(v[i].c!=v[start].c||v[i].w!=v[start].w)start=j=i;
                    while(j<i && v[i].i-v[j].i>=144)j++;
                    ct+=j-start;
                    if(mode==2)
                        for(int h=start;h<j;h++)
                            if((s[(v[i].i+v[h].i)/2].w&mw)==v[i].w)mid++;
                }
            }
            cout<<","<<ct;
            if(mode==2)cout<<","<<mid;
        }
        cout<<endl;
    }
}
