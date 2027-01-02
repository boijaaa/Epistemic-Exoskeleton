#include "../closure/core12.h"
// Independently rebuild shape totals, the normalized sets and the list of eligible cores.
int main() {
    int e=0,n=0,pm[8]={};
    set<Multi<7>> all;
    set<Multi<4>> fixed4;
    set<Multi<5>> five[3];
    while(readable(e)) {
        n++;
        Multi<7> h;
        copy_n(P.begin(),7,h.begin());
        for(auto r:h){
            int mask=0;
            assert(r[0]&1);
            for(auto b:r){assert(b && !(b&mask));mask|=b;}
            assert(mask==4095);
        }
        assert(t.unique(P,7));
        assert(all.insert(canonize(h)).second);
        int k=0;
        Multi<4> q{};
        for(auto r:h)if(!n1(r))k++;
        pm[k]++;
        if(k==3){
            int j=0;for(auto r:h)if(n1(r))q[j++]=r;
            fixed4.insert(canonize(q));
        }
        for(int x=0;x<7;x++)for(int y=x+1;y<7;y++){
            Multi<5> f;
            int j=0,s=0,m=0;
            for(int z=0;z<7;z++)if(z!=x&&z!=y){
                f[j++]=h[z];s+=n1(h[z]);m+=!n1(h[z]);
            }
            if(!m||(m==1&&s<=6)||(m==2&&s<=5))five[m].insert(canonize(f));
        }
    }
    cout<<"Distinct rigid systems "<<n<<" by PM "<<pm[0]<<" "<<pm[1]<<" "<<pm[2]<<" "<<pm[3]<<endl;
    cout<<"Nonmatching cores of 3 PM systems "<<fixed4.size()<<endl;
    cout<<"Eligible five-row cores "<<five[0].size()<<" "<<five[1].size()<<" "<<five[2].size()<<endl;
    assert(n==4571 && pm[0]==129 && pm[1]==1500 && pm[2]==2562 && pm[3]==380);
    assert(fixed4.size()==380);
    assert(five[0].size()==11326 && five[1].size()==3191 && five[2].size()==1960);
}
