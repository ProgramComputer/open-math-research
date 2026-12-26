// c++ -std=c++17 -O3 checks.cpp -o checks && ./checks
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

struct Stat{
    const char *name;
    U bound, largest;
    I n=0;
    void test(U z,I k) {
        if(largest<z){largest=z;n=k;}
        if(!(z<bound)){
            std::fprintf(stderr,"%s %.9f >= %.9f at %lld\n",name,z.x/double(Q),bound.x/double(Q),(long long)k);
            std::abort();
        }
    }
    void print() const {
        std::printf("%-16s %10.9f   n=%lld   < %.9f\n",name,largest.x/double(Q),(long long)n,bound.x/double(Q));
    }
};

Stat tests[]={
    {"secular",rat(6515,10000)},
    {"S2 value",rat(765,1000)},{"S2 derivative",rat(26,1000)},
    {"joint value",rat(82,100)},{"joint deriv",rat(30,1000)},
    {"small S",rat(69,100)},{"geom value",rat(76,1000)},{"geom deriv",rat(12,1000)},
    {"tangent 1 a",rat(233,1000)},{"tangent 1 b",rat(978,1000)},
    {"tangent 2 a",rat(405,1000)},{"tangent 2 b",rat(410,1000)},
    {"mass",rat(79,100)},{"phase",rat(81,100)},{"moment1",rat(32,1000)},
    {"moment2",rat(9,1000)},{"damping",rat(15,100000)},
    {"variation",rat(114,10)},{"cosine",rat(10,100)}
};

I C(I i){return (2*i+1)*(i+1);}
void check(I m){
    I n=2*m,N=n+1,M=C(m);
    auto T=[M](I j){return M-C(j);};
    U D=rat(574,100),g=rat(84,100),v=rat(866,1000),tau=rat(1003,1000);
    U secular,d2,dd2,joint,joind,small,geom,geomd,y0[2],y1[2];
    U L=rat(114,100)/N+rat(4*m-1,2*m*(2*m-1));
    auto a=[&](I i){return D*(U(M)+D)/T(i)*(4*(m-i)+1)/T(m-i-1);};
    auto c=[&](I i){return a(i)*((2*i+1)*(2*i+2))/(4*i+3);};
    for(I i=1;i<m;++i){
        I j=m-i,k=2*i+1;
        secular=secular+rat(M,T(j))*(4*j+1)/T(j-1)*rat(C(i),T(i));
        U w=a(i);
        U d=rat(8,10)*root((U(k)+rat(6,10))*(U(1)+U(2)/(v*v)/((2*k+1)*(2*k+1))));
        d2=d2+w*d/lower(2*j*N);
        dd2=dd2+w*d/T(j);
        U J=w*g*root(k+U(2)/v);
        joint=joint+J/lower(2*j*N);
        joind=joind+J/T(j);
        U P=j==1?c(i):c(i)*(rat(1,i)+rat(1,j));
        U W0=g*tau*(P/lower((k+1)*N)+(i==1?c(i)/lower(2*N):U(0)));
        U Z=rat(13,10)*root(rat(N,2*j));
        U Z0=root(L*(Z+root(Z*Z+L*4*(N*N)/T(j)))/2);
        small=small+W0*std::max(root(2)*L,Z0);
        geom=geom+W0/lower(2*j);
        geomd=geomd+W0*root(N)/T(j);
        U e=rat(4*j-1,2*j*(2*j-1));
        if(j>1){
            U H=g*tau*c(i+1)*e/lower((k+1)*N);
            for(int t=0;t<2;++t){
                U p=rat(t==0?1:8,10)*(2*j-1);
                U z=lower(p+rat(335,100));
                y0[t]=y0[t]+H*(p/2+rat(335,100))/z;
                y1[t]=y1[t]+H*(2*j-1)/2/z;
            }
        }
        L=L+e;
    }
    int index=0;
    for(U x:{secular,d2,dd2,joint,joind,small,geom,geomd,y0[0],y1[0],y0[1],y1[1]}) tests[index++].test(x,n);
    std::vector<I> f(m+1);
    U mass,phase,moment1,moment2,damp,second;
    for(I i=0;i<m;++i){
        for(I b=0;b<=1;++b){
            if(!i&&!b)continue;
            I j=m-i-b;
            U r=rat(20000,31415)*rat(10*i+8,5)*rat(10*j+8,5)/rat(2*n+3,2);
            U w=D*(U(M)+D)/T(i)*root(r)/T(j);
            assert(w<rat(1,10));
            U lambda=rat(4*i+3,2);
            mass=mass+w;
            phase=phase+w*rat(3-2*b,2);
            moment1=moment1+w/lambda;
            moment2=moment2+w/lambda/lambda;
            damp=damp+w/T(i);
            if(i){
                f[i+b]+=w.x;
                second=second+w*((i+b)*(i+b))/(m*m);
            }
        }
    }
    I var=f[m];
    for(int j=1;j<=m;++j)var+=std::abs(f[j]-f[j-1]);
    for(U x:{mass,phase,moment1,moment2,damp,U::raw(m*var)}) tests[index++].test(x,n);
    I p=(n<384?6:n<700?3:n<2500?2:1);
    I minimum=0;
    constexpr I B=I(1)<<30;
    for(I q=0;q<=80*p;++q){
        I y=m*p,den=y*y+q*q;
        I co=B*(y*y-q*q)/den,si=B*(2*y*q)/den;
        I x=B,z=0,sum=0;
        for(I j=1;j<=m;++j){
            I x1=(co*x-si*z)/B;
            z=(si*x+co*z)/B;
            x=x1;
            sum+=f[j]*x;
        }
        minimum=std::min(sum,minimum);
    }
    tests[index++].test(U::raw((-minimum+B-1)/B)+rat(1,10000)+second/(2*p*p),n);
}
int main(){
    for(I m=128;m<4730;++m) check(m);
    for(const auto &x:tests)x.print();
}
