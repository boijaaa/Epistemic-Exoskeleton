#define main previous_main
#include "collapse.cpp"
#undef main
// All real branches must be reachable. Only the target is in the artificial dictionary.
int main(){
 Test t(3); t.b=500; int good=0;
 mt19937 gen(73);
 auto word=[&](int d){string w="01";while(w.size()<(unsigned)d)w+=char('0'+gen()%2);return w;};
 auto power=[](string w,int k){string u;while(k--)u+=w;return u;};
 for(int h=0;h<7;h++){
  for(int d=4;d<160;d+=2)t.dn[d]=2*d-loss(h,d);
  for(int d=4;d<160;d+=2)if(t.dn[d]<K)for(int c:{-11,0,loss(h,d)/2,loss(h,d)}){
   string u=word(d),p=c<0?word(-c):"";
   string x=p+power(u,3).substr(max(0,c)),y=p+power(u,2).substr(max(0,c));
   for(int j=0;j<4;j++){
     int dd=j?4+2*(gen()%5):4+2*(gen()%26);
     string v=word(dd),sep=word(4);
     x+=sep+power(v,3);y+=sep+power(v,2);
   }
   string rest=word(512);x+=rest;y+=rest;
   t.x={};for(int i=0;i<512;i++)t.x.a[i/64]|=U(x[i]-48)<<(i%64);
   V w=0;for(int i=0;i<K;i++)w|=V(y[i]-48)<<i;
   if(w==(t.x.sl(0)&keep))continue;
   t.head[bucket(w)]=496;t.nxt[496]=-1;t.pat[496]=w;t.hits=20;
   t.trials();assert(t.hits>20);good++;t.head[bucket(w)]=-1;
  }
 }
 cout<<"synthetic positives passed "<<good<<endl;
}
