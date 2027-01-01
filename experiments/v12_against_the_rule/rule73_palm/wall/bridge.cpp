#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
using V=vector<int>;
const int LIM=6800000;
struct S{
 int T,n; int signature[620][160]; bool A[620][160]; int B[620][160];
 void init(int n_,int T_,string s){
   n=n_/2; T=T_; assert(T==616 && n==154);
   for(int t=0;t<T;t++){
     for(int j=0;j<n;j++)A[t][j]=(s[2*j]=='0');
     string v=s; for(int j=0;j<n*2;j++){int a=s[(j+n*2-1)%(n*2)]-48,b=s[j]-48,c=s[(j+1)%(n*2)]-48; v[j]=48+(73>>(4*a+2*b+c)&1);}
     s=v;
   }
   for(int t=0;t<T;t++)for(int i=0;i<n;i++){
     signature[t][i]=(5*t-36*i+616*100)%616;
   }
   int tab[616]; fill(tab,tab+616,-1);
   for(int t=0;t<T;t++)for(int i=0;i<n;i++){ int &x=tab[signature[t][i]]; if(x==-1)x=A[t][i]; else assert(x==A[t][i]); }
   for(int t=0;t<T;t++)for(int i=0;i<n;i++){
     int p=0;while(p<=2&&!A[(t+p)%T][i])p++;assert(p<=2);B[t][i]=p;
   }
 }
 struct P{int u,j,shift;};
 struct Node{U z;int in=0,out=0;};
 // Check deterministic 7-step return map at wall times, for every relative phase.
 bool closes(vector<P> &ph,const vector<vector<U>> &z,int w){
    int L=ph.size();V start(L+1);
    for(int b=0;b<L;b++)start[b+1]=start[b]+z[b].size();
    int Z=start[L];V to(Z,-1),deg(Z);
    constexpr int pad=12;
    for(int b=0;b<L;b++){
      int c=(b+7)%L;
      auto [t,j,d]=ph[b];
      unsigned long long now=0,two=0;
      auto put=[&](int i,int v){if(!v)now|=1ULL<<i;else if(v==2)two|=1ULL<<i;};
      for(int i=0;i<pad;i++)put(i,B[t][(j+i-pad+16*n)%n]);
      for(int i=0;i<12;i++)put(i+pad+w,i==0?0:(i-1)%6/2);
      int m=0;
      for(auto v:z[b]){
        int a=start[b]+m++;
        auto r=now,k=two;
        for(int i=0;i<w;i++){
          int x=(v>>(2*i))&3;
          if(!x)r|=1ULL<<(i+pad);
          else if(x==2)k|=1ULL<<(i+pad);
        }
        if((r>>(pad+w-1))&1)continue; // wall starts with a black cell at this clock
        for(int h=0;h<7;h++){
          auto v=r&((r<<1)^(r>>1));r=~(r|k);k=v;
        }
        auto read=[&](int i){return ((r>>(i+pad))&1)?0:1+int((k>>(i+pad))&1);};
        bool ok=true;
        for(int i=-4;i<2;i++)if(read(i)!=B[(t+7)%T][(j+i+16*n)%n]){ok=false;break;}
        if(!ok)continue;
        U u=0;for(int i=0;i<w;i++)u+=U(read(i+2))<<(2*i);
        auto it=lower_bound(z[c].begin(),z[c].end(),u);
        if(it==z[c].end()||*it!=u)continue;
        to[a]=start[c]+(it-z[c].begin());deg[to[a]]++;
      }
    }
    V q;
    for(int i=0;i<Z;i++)if(!deg[i])q.push_back(i);
    for(int j=0;j<(int)q.size();j++){int h=to[q[j]];if(h>=0&&!--deg[h])q.push_back(h);}
    return q.size()!=Z;
 }
 int orbit(vector<P> &ph,int maxw){
   int L=ph.size();
   vector<vector<U>> z(L,vector<U>(1,0));
   if(closes(ph,z,0)) return -1000;
   for(int w=1;w<=maxw;w++){
     U end=U(1)<<(2*w-2); V start(L+1);
     vector<Node> N;
     for(int b=0;b<L;b++){
       auto [t,j,d]=ph[b];
       start[b]=N.size();
       for(int v=0;v<3;v++)for(U k:z[b]){
         U x=k+v*end;
         if(A[t][(j+n-1)%n] && ((x%4==0)!=A[t][j]))continue;
         N.push_back({x});
       }
     }
     start[L]=N.size();
     cerr<<w<<" "<<L<<" "<<start[L]<<endl; if(start[L]>LIM)return -w;
     vector<pair<int,int>> E; 
     for(int b=0;b<L;b++){
       auto [t,j,d]=ph[b]; int c=(b+1)%L;
       for(int h=start[b];h<start[b+1];h++){
         U x=N[h].z,y=0;int a=A[t][(j+n-1)%n];
         for(int r=0;r<w;r++){
           int v=x%4;x>>=2;
           int next=(v?v-1:1+(a^(x%4==0))); 
           y|=U(next)<<(2*r);a=!v;
         }
         for(int al=0;al<=a;al++){
           U p=al?(y>=2*end?y-end:y+end):y;
           if(d && (int)(p%4)!=B[(t+1)%T][j])continue;
           for(int u=0;u<1+2*d;u++){
             if(d&&a && ((al==0&&u==0)||(al==1&&u==2)))continue;
             U out=(p>>(2*d))+u*end;
             int l=start[c],r=start[c+1];
             while(l<r){int m=(l+r)/2;if(N[m].z<out)l=m+1;else r=m;}
             if(l<start[c+1]&&N[l].z==out){
               N[h].out++;N[l].in++;E.emplace_back(h,l);
             }
           }
         }
       }
     }
     auto good=[&](int i){return N[i].in>0&&N[i].out>0;};
     V pred(N.size()+1),succ(N.size()+1);
     for(int j=0;j<(int)N.size();j++){
       pred[j+1]=pred[j]+N[j].in;
       succ[j+1]=succ[j]+N[j].out;
     }
     V R(E.size()),idx=pred,Q;
     for(auto [h,l]:E) R[idx[l]++]=h;
     for(int h=0;h<(int)N.size();h++)if(!good(h))Q.push_back(h);
     while(!Q.empty()){
       int h=Q.back();Q.pop_back();
       for(int j=pred[h];j<pred[h+1];j++){int i=R[j];if(good(i)&&!--N[i].out)Q.push_back(i);}
       for(int j=succ[h];j<succ[h+1];j++){int i=E[j].second;if(good(i)&&!--N[i].in)Q.push_back(i);}
     }
     // Nontrivial trajectory must be on a cycle that contains a pivot.
     V seen(N.size()),order,stack;
     for(int root=0;root<(int)N.size();root++)if(good(root)&&!seen[root]){
       stack.push_back(root);
       while(stack.size()){
         int j=stack.back();stack.pop_back();
         if(j<0){order.push_back(~j);continue;}
         if(seen[j])continue;
         seen[j]=1;stack.push_back(~j);
         for(int h=succ[j];h<succ[j+1];h++)if(good(E[h].second)&&!seen[E[h].second])stack.push_back(E[h].second);
       }
     }
     V comp(N.size(),-1),pivot(N.size());
     for(int b=0;b<L;b+=7)for(int h=start[b];h<start[b+1];h++){
       if(((N[h].z%4==0)!=A[ph[b].u][ph[b].j]))pivot[h]=1;
     }
     reverse(order.begin(),order.end());V keep;
     for(int root:order)if(comp[root]<0){
       int cnt=0,has=0;
       stack.push_back(root);comp[root]=keep.size();
       while(stack.size()){
         int j=stack.back();stack.pop_back();cnt++;has|=pivot[j];
         for(int h=pred[j];h<pred[j+1];h++){
           int q=R[h];if(good(q)&&comp[q]<0){comp[q]=keep.size();stack.push_back(q);}
         }
       }
       keep.push_back(cnt>1&&has);
     }
     bool survive=false;
     for(int b=0;b<L;b++){
       auto [t,j,d]=ph[b];z[b].clear();
       for(int h=start[b];h<start[b+1];h++)if(good(h)&&keep[comp[h]]){
         z[b].push_back(N[h].z);
         if(b%7==0 && ((N[h].z%4==0)!=A[t][j]))survive=true;
       }
     }
     if(!survive)return w;
     if(closes(ph,z,w))return -1000-w;
   }
   return 0;
 }
 int check(int W){
   set<int> seen;
   int far=0;bool reached=false;
   for(int i=0;i<n;i++)for(int t=0;t<T;t++){
     if(seen.count(signature[t][i]))continue;
     vector<P> ph;
     int j=i,u=t;
     do{
       if(ph.size()%7==0)seen.insert(signature[u][j]);
       int d=(ph.size()%7==0||ph.size()%7==3);ph.push_back({u,j,d});
       j=(j+d)%n;u=(u+1)%T;
     }while(signature[u][j]!=signature[t][i]||ph.size()%7!=0);
     int v=orbit(ph,W);if(v<0)return v;
     far=max(far,v);reached|=v==0;
   }
   return reached?0:far;
 }
} s;
int main(int argc,char**argv){
 int n,d,T,c,k=0,W=atoi(argv[1]);string a;
 assert(W>0&&W<=40);
 while(cin>>n>>d>>T>>c>>a){
   k++;
   if(argc>2&&k!=atoi(argv[2]))continue;
   s.init(n,T,a); cout<<k<<" "<<n<<" "<<T<<" "<<s.check(W)<<endl;
 }
}

