#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <algorithm>
#include <vector>
#include <array>
#include <ctime>
#include <cstdlib>
using namespace std;
#ifdef __FAST_MATH__
#error disable fast math
#endif
#ifdef NDEBUG
#error enable assertions
#endif
static_assert(numeric_limits<double>::digits==53&&numeric_limits<double>::is_iec559);
constexpr int L=2;
using Vec=double __attribute__((ext_vector_type(L)));
struct Mx {double a,b,c,d,e;};
struct Pair {Mx zero,inf;};
struct Rw {Vec r,s;};
struct Cost {Vec orig,orig0,rev,rev0,small;};
inline Vec high(Vec a,Vec b){return __builtin_elementwise_max(a,b);}
inline Vec low(Vec a,Vec b){return __builtin_elementwise_min(a,b);}
template<bool polygon> inline Vec score(Vec a,Vec b,Vec c){
    Vec p=a-b; c=low(0.,c);
    if constexpr(polygon){
        p=__builtin_elementwise_abs(p);
        return .5*((a+b)-high(p,-c)-.414214*low(p,-c));
    }else return .5*((a+b)-__builtin_elementwise_sqrt(p*p+c*c));
}
inline Vec trunc(Vec a,Vec b,Vec c,double k){
    return a+(k*k*low(0.,b-a)+k*low(0.,c))/(1+k*k);
}
template<bool shortbox,bool polygon=false>
Cost scoreAngles(double k,int m,const Pair* __restrict X,const Rw* __restrict Y){
    Vec A=0,B=0,C=0,D=0,E=0,a=0,b=0,c=0,d=0,e=0;
    Vec best=0,best0=0,base=0,base0=0;
    Vec mx=0,mx0=0,extra=0,small=0;
    for(int j=m-1;j>=1;j--){
        auto [z,i]=X[j];
        auto [r,s]=Y[j];
        A+=i.a*r;B+=i.b*r;C+=i.c*r;D+=i.d*s;E+=i.e*s;
        a+=z.a*r;b+=z.b*r;c+=z.c*r;d+=z.d*s;e+=z.e*s;
        Vec p=a+d,q=c+e,u=A+D,v=C+E;
        base=low(base,score<polygon>(p-u,b-B,q-v));
        base0=low(base0,low(0.,d-D)+.5*low(0.,e-E));
        best=low(best,score<polygon>(u,B,v)+base);
        best0=low(best0,low(0.,D)+.5*low(0.,E)+base0);
        if constexpr(shortbox){
            extra=low(extra,trunc(p-u,b-B,q-v,k));
            small=low(small,trunc(u,B,v,k)+extra);
        }
        mx=high(mx,p);mx0=high(mx0,a);
    }
    return {a+d-mx,a-mx0,best,best0,small};
}
int C(int i){return i*(2*i+1);}
int B(int i){return (i+1)*(2*i+1);}
double sq(double z){return z*z;}
double coss(double a) {
    double z=a*a, s=1;
    for(int k=14;k>=1;k--)s=1-s*z/(2*k*(2*k-1));
    return s;
}
double sins(double a) {
    double z=a*a, s=1;
    for(int k=14;k>=1;k--)s=1-s*z/(2*k*(2*k+1));
    return a*s;
}
template<class F>
void states(int m,double angle,F use){
    int n=2*m;
    assert(angle>=.6&&angle<=180);
    double x=coss(angle/n),u=sins(angle/n);
    double a=1,b=0,h=1,q=0,g=0,r=1;
    static double A[4100],B[4100];
    for(int k=0;k<n;k++){
        if(!(k&1)){A[k/2]=a;B[k/2]=b;}
        double v=b*k/(k+1);
        b=u*a+x*v;a=x*a-u*v;
    }
    for(int k=n;k>=2;k--){
        if(!(k&1)&&k!=n)use(k/2,h,q,g,r,a,b,u,x,A[k/2],B[k/2]);
        double p=x*h-u*q,w=x*g-u*r;
        q=(q*x+h*u)*(k-1)/k;r=(r*x+g*u)*(k-1)/k;
        h=p;g=w;
    }
}
struct Coef { double V,K,il,h,eta; };
struct Engine {
    int m,n;
    vector<Coef> coef;
    Engine(int m):m(m),n(2*m),coef(m){
        int M=C(m);
        for(int j=1;j<m;j++){
            int i=m-j;double K=1./(M-B(i-1));
            coef[j]={double(M)*(4*i+1)/(M-B(i))/(M-C(j)),K,double(m)/i,double(j)/m,1.-2*i*K};
        }
        double a=0,b=0;
        for(int j=1;j<m;j++){auto t=coef[j];a+=t.V*t.il;b+=t.V*n*n*t.K;}
        assert(a<20 && b<8200);
    }
    void column(double b0,Pair* out){
        states(m,b0,[&](int i,double h,double q,double g,double r,double p,double s,double u,double x,double,double){
            int j=m-i;
            auto [V,K,il,t,eta]=coef[j];
            double a=u==0?0:K*n*x/u, d=u*n/x;V*=x;
            double A=q*il,B=r*il;
            double R=u==0?0:eta*B+a*g,F=eta*A;
            out[j].zero={V*p*R,V*s*F,-V*(p*F+s*R),V*(n*n*K*h+d*F),V*d*R};
            out[j].inf={V*p*(B-h),V*s*A,-V*(p*A+s*(B-h)),V*d*A,V*d*B};
        });
    }
    void row(double a0,Rw* out,int lane){
        states(m,a0,[&](int j,double h,double,double,double,double,double,double u,double x,double,double b){
            out[j].r[lane]=h;out[j].s[lane]=u==0?C(j)/double(n*n):x*b*coef[j].h/(n*u);
        });
    }
};
