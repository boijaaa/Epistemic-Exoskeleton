// Direct implementation of the padded two-row certificate for arbitrary ECA.
#include <bits/stdc++.h>
using namespace std;
string step(const string& f,char &bg,int rule){
    string x=string(2,bg)+f+string(2,bg),y;
    y.reserve(f.size()+2);
    for(int j=0;j<(int)f.size()+2;j++)
        y.push_back((rule>>(4*x[j]+2*x[j+1]+x[j+2]))&1);
    bg=(rule>>(7*bg))&1;
    return y;
}
bool test(const string &a,const string &b,int p,int &dmax){
    int n=a.size(),D=2*p;
    assert(n<65535 && (int)b.size()==n+D);
    int w=D+1;size_t S=size_t(n+1)*w;
    vector<uint16_t> lcp(S);
    vector<char> dp(S);
    dp[0]=1;dmax=0;
    for(int i=n-1;i>=0;i--)for(int d=0;d<=D;d++)
        if(a[i]==b[i+d])lcp[i*w+d]=1+lcp[(i+1)*w+d];
    for(int i=0;i<n;i++)for(int d=0;d<=D;d++){
        int j=i*w+d;
        if(!dp[j])continue;
        dmax=max(dmax,d);
        if(lcp[j])dp[j+w]=1;
        if(lcp[j]<=D)continue;
        for(int z=1;z<=D-d && D+z<=lcp[j];z++){
            int k=1+(D+z-1)/z,s=k*z;
            if(lcp[j]>=s && lcp[j+z]>=s)dp[j+s*w+z]=1;
        }
    }
    return dp[n*w+D];
}
int main(){
    cout<<"rule,t,p,match,max_offset_before_end\n";
    for(int rule:{73,204,254}){
        string r(1,1);char bg=0;
        vector<int> times=rule==73?vector<int>{1024,2048,3072,4096,8192}:vector<int>{4096};
        for(int i=0;i<=times.back();i++){
            if(count(times.begin(),times.end(),i)){
                string b=r;char g=bg;
                for(int p=1;p<=672;p++){
                    b=step(b,g,rule);
                    if(p!=504&&p!=532&&p!=560&&p!=672)continue;
                    int d;bool v=test(r,b,p,d);
                    cout<<rule<<","<<i<<","<<p<<","<<v<<","<<d<<endl;
                    if(rule!=73)assert(v);
                }
            }
            r=step(r,bg,rule);
        }
    }
}
