struct U{
 using Z=__uint128_t;
 Z h,l;
 U(Z lo=0,Z hi=0): h(hi),l(lo){}
 U operator<<(int n)const{if(n==0)return *this;if(n>=128)return U(0,l<<(n-128));return U(l<<n,(h<<n)|(l>>(128-n)));}
 U operator>>(int n)const{if(n==0)return *this;return U((l>>n)|(h<<(128-n)),h>>n);}
 void operator>>=(int n){*this=*this>>n;}
 void operator|=(U r){l|=r.l;h|=r.h;}
 friend U operator*(int v,U r){return U(v*r.l,v*r.h);}
 bool operator<(U r)const{return h!=r.h?h<r.h:l<r.l;}
 bool operator>=(U r)const{return !(*this<r);}
 bool operator==(U r)const{return h==r.h&&l==r.l;}
 int operator%(int a)const{assert(a==4);return l%4;}
 U operator+(U a)const{return U(l+a.l,h+a.h);}
 U operator-(U a)const{return U(l-a.l,h-a.h);}
};
