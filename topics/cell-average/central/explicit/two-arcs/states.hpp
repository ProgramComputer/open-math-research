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
inline Vec high(Vec a,Vec b){return __builtin_elementwise_max(a,b);}
inline Vec low(Vec a,Vec b){return __builtin_elementwise_min(a,b);}
inline Vec score(Vec a,Vec b,Vec c){
    Vec p=a-b; c=low(0.,c);
    return .5*((a+b)-__builtin_elementwise_sqrt(p*p+c*c));
}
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

struct Quad{double a,b,c,d,e;};
struct Col{Quad k,l;};
struct Row{Vec p,q,d;};
struct Scores{Vec f1,f0,b1,b0;};
Scores sign(int m,const Col * __restrict A,const Row * __restrict B){
    Vec a=0,b=0,c=0,d=0,e=0,f=0,g=0,h=0,k=0,l=0;
    Vec z=0,t=0,za=0,ta=0,rev=0,rev0=0,q=0,s=0,v=0;
    for(int i=m-1;i>=1;--i){
        auto [K,H]=A[i]; auto [x,y,r]=B[i];
        a+=x*K.a;b+=x*K.b;c+=x*K.c;d+=r*K.d;e+=r*K.e;
        f+=x*H.a;g+=x*H.b;h+=x*H.c;k+=r*H.d;l+=r*H.e;
        Vec p=a+d,u=c+e;
        z=low(z,score(f+k-p,g-b,h+l-u));
        t=low(t,low(0.,k-d)+.5*low(0.,l-e));
        za=low(za,score(p,b,u)+z);
        ta=low(ta,low(0.,d)+.5*low(0.,e)+t);
        int j=m-i;
        q+=A[j].l.a*B[j].p;
        s+=A[j].l.a*B[j].q;
        v+=A[j].l.d*B[j].d;
        Vec r0=score(q,0.,s);
        rev=low(rev,r0+v);rev0=low(rev0,r0);
    }
    return {za,ta,rev,rev0};
}

int C(int i){return (2*i+1)*(i+1);}
struct Engine{
    int m,n,M;
    vector<double> coeff;
    Engine(int order):m(order),n(2*m+1),M(C(m)),coeff(m){
        for(int i=1;i<m;i++){
            int j=m-i;
            coeff[i]=double(M+6)*(4*j+1)/(M-C(i))/(M-C(j-1));
        }
    }

    template<bool col>
    void axis(double angle,Col* out,Row *rows,int lane){
        assert(angle>=.25 && angle<273);
        double x=coss(angle/n),u=sins(angle/n);
        static double D[4800];
        double p=1,b=0;
        for(int k=1;k<=n;k++){
            double t=b*(k-1)/k;
            b=u*p+x*t;p=x*p-u*t;
            if((k&1)&&!col) D[(k-1)/2]=b*k/(u*(n*n));
        }
        double h1=1,h2=0,q1=0,q2=1;
        for(int k=n;k>=3;k--){
            if((k&1)&&k<n){
                int j=(k-1)/2,i=m-j;
                if constexpr(col){
                    double a=n*(x*q1+u*h1)/k, w=n*(x*q2+u*h2)/k;
                    double V=n*u, g=double(n)/(u*(M-C(j)));
                    double ell=x*(w+g*h2),inf=x*w-h1;
                    double ap=x*a, wp=x*w, X=coeff[i];
                    out[i]={{X*p*inf,X*b*ap,-X*(p*ap+b*inf),X*V*ap,X*V*wp},
                            {X*p*ell,X*b*ap,-X*(p*ap+b*ell),X*V*x*(a+g*h1),X*V*ell}};
                }else{
                    rows[j].p[lane]=h1;rows[j].q[lane]=h2;rows[j].d[lane]=D[j];
                }
            }
            double a=x*h1-u*q1,b1=x*h2-u*q2;
            q1=(u*h1+x*q1)*(k-1)/k;q2=(u*h2+x*q2)*(k-1)/k;
            h1=a;h2=b1;
        }
    }
};
