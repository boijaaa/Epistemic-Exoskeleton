#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(){
 ifstream f("big.bin",ios::binary); vector<U>F(80000002);f.read((char*)F.data(),F.size()*8);assert(f);assert(f.peek()==EOF);
 string s[2]={"200021","021200"}, e[2]={"010100","100010"};
 int prev=-1, n=0, even=0, nall=0, n6=0,mx=0;
 for(int t=0; t<80000000;t++){
    if((F[t]&6)!=6) continue;
    int a=prev;prev=t+1;if(a<0)continue;int g=prev-a;nall++;
    if (g<=3)continue;
    n++;even+=1-a%2;int L=(g-1)/3;assert(L>0&&L<63);int h=a+2;
    U q=F[h],r=F[h+1],w=F[h+2],J=q&(q>>1);
    int changes=0; n6+=L>=6; mx=max(mx,L);
    for(int i=1;i<=L;i++){
      int c=(q>>i&1)?0:2-(r>>i&1);
      int change=((r^w)>>i&1)^1;
      assert(change==(((J>>i)^(J>>(i-1)))&1));
      assert(c==s[a%2][(i-1)%6]-'0');
      assert(change==e[a%2][(i-1)%6]-'0');
      assert(((w>>i)&1)==((h+i)%2));changes+=change;
      if(a==15757808&&change)cout<<i<<" ";
    }
    if(a==15757808) cout<<"changed="<<changes<<" of "<<L<<endl;
 }
 cout<<nall<<" long="<<n<<" even="<<even<<" L>=6 "<<n6<<" mx="<<mx<<endl;
}
