// clang++ -O3 -std=c++17 outer.cpp -o outer && ./outer
#ifdef NDEBUG
#error "assertions must be enabled"
#endif
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>

using I = std::int64_t;
using W = __int128;
constexpr I Q = 1000000000;

// Outward bounds for positive scalars. Every operation rounds up,
// except that lower() returns a lower bound on an exact square root.
struct U {
    I x;
    static U raw(W y) {
        assert(y >= 0 && y <= INT64_MAX);
        U r;
        r.x = I(y);
        return r;
    }
    U() : x(0) {}
    U(I a) : x(0) { *this = raw(W(a)*Q); }
    friend U operator+(U a, U b){return raw(W(a.x)+b.x);}
    friend U operator*(U a, U b){return raw((W(a.x)*b.x+Q-1)/Q);}
    friend U operator/(U a, U b){assert(b.x>0);return raw((W(a.x)*Q+b.x-1)/b.x);}
    friend bool operator<(U a,U b){return a.x<b.x;}
};
U rat(I a,I b){return U(a)/b;}
U lower(U a){
    W w=W(a.x)*Q;
    I x=I(std::sqrt((long double)w));
    while(W(x)*x>w)--x;
    while(W(x+1)*(x+1)<=w)++x;
    assert(W(x)*x<=w && W(x+1)*(x+1)>w);
    return U::raw(x);
}
U root(U a){return U::raw(lower(a).x+1);}

I C(I i){ return (2*i+1)*(i+1); }
U tau(U R){ return root(U(1)+U(2)/U::raw(2*R.x-Q)); }
U transfer(I k,U R,I N){
    if(k*R.x<N*Q)return std::min(U(1),root(U(10)/(3*R)));
    U den=U::raw((2*k+1)*R.x-N*Q);
    return std::min(U(1),root((U(k)+U(2*k*N)/den)/N));
}

struct Row{
    U c,A,p,P,L,D,decay;
};
U check(I m,U S,U B,const Row *rows){
    I N=2*m+1,M=C(m),q=m-(m+75)/150;
    U tauS=tau(S),eta=rat(1051,1000)*std::min(U(1),rat(8,10)*tauS/lower(S));
    U W0=2*B/N,direct,split,part;
    U V=transfer(2*m-1,S,N);
    for(I i=1;i<m;i++){
        const Row &h=rows[i];
        I j=m-i;
        U Z=tauS*root(rat(N,2*j))+V*(N*N)/S/(M-C(j));
        W0=W0+V*B*rat(4*j+3,(2*j+2)*(2*j+1));
        U Y=std::min(W0,Z);
        U a=eta*h.decay,d=rat(1051,1000)*h.D*B/(N*N);
        U cost=h.c*std::min(a*Y+d*Z,Z*root(a*a+d*d+rat(1,10)*a*d));
        direct=direct+cost;
        V=transfer(2*j-1,S,N);
        if(i>q){split=split+cost;continue;}
        split=split+h.c*d*Z;
        if(i==1)part=part+h.A*h.p*Y;
        if(i==q)part=part+h.A*h.P*Y;
        else part=part+h.P*(h.A*h.L*Y+rows[i+1].A*B*rat(4*j-1,2*j*(2*j-1))*V);
    }
    return std::min(direct,split+eta*part);
}
struct Cover {
    I lo,hi,count=0,top=0,start=0,end=0;
    U bound,largest;
    std::vector<Row> rows;
    Cover(I l,I h,I v):lo(l),hi(h),bound(rat(v,1000)){}
    void slice(I m,I s,I b){
        I N=2*m+1,M=C(m);
        U S=rat(s,1000),B=rat(b,1000),R=std::max(U(220),S);
        U ts=tau(R),der=rat(91,100)*U(N)/R*root(U(N)/R);
        if(s>=220*1000||s==1000){
            rows.resize(m);
            for(I i=1;i<m;i++){
                I k=2*i+1,j=m-i;
                Row &h=rows[i];
                h.c=rat(M+6,M-C(i))*(4*j+1)/(M-C(j-1));
                h.A=h.c*(k*(k+1))/(2*k+1);
                h.p=ts*root(rat(N,2*i))/R;
                h.P=ts*root(rat(N,2*i+2))/R;
                h.L=rat(1,i)+rat(1,j);
                h.D=std::min(U(C(i)),der*root(k+1));
                h.decay=transfer(k,R,N);
            }
        }
        U cost=check(m,S,B,rows.data());
        if(!(cost<bound)){
            if(b-s<2){
                std::printf("FAIL %lld %lld %.9f\n",(long long)m,(long long)s,cost.x/double(Q));
                std::abort();
            }
            I mid=(s+b)/2;
            slice(m,s,mid);slice(m,mid,b);
        }else{
            count++;
            if(largest<cost){ largest=cost;top=m;start=s;end=b; }
        }
    }
    void run(){
        for(I m=lo;m<=hi;m++){
            I stop=(2*m+1)*1000;
            for(I s=1000,b;s<stop;s=b){
                b=std::min(stop,s+s/4);slice(m,s,b);
            }
            if(m%128==0)std::fprintf(stderr,"m=%d\n",int(m));
        }
        std::printf("m=%d..%d  %d intervals  %.9f < %.3f  m=%d [%d,%d]/1000\n",
          int(lo),int(hi),int(count),largest.x/double(Q),bound.x/double(Q),int(top),int(start),int(end));
    }
};
int main(){
    Cover(128,511,280).run();
    Cover(512,4729,289).run();
}
