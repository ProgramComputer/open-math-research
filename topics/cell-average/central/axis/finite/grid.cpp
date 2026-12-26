// Compile with ordinary binary64 round-to-nearest, -ffp-contract=off and no fast-math.
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <algorithm>

struct Ball {
    double c, r;
    Ball(double x=0):c(x),r(0){}
    Ball(double x,double s):c(x),r(s){}
    static Ball rounded(double x,double s){
        double r=(s+4.e-16*std::abs(x))*1.000000000001+1.e-280;
        assert(std::abs(x)<1.e20 && r<1.e20);
        return {x,r};
    }
    friend Ball operator+(Ball a,Ball b){return rounded(a.c+b.c,a.r+b.r);}
    friend Ball operator-(Ball a,Ball b){return rounded(a.c-b.c,a.r+b.r);}
    friend Ball operator*(Ball a,Ball b){
        return rounded(a.c*b.c,a.r*(std::abs(b.c)+b.r)+std::abs(a.c)*b.r);
    }
    friend Ball operator/(Ball a,Ball b){
        assert(b.c>2*b.r && b.c>.5);
        double t=a.c/b.c;
        return rounded(t,(a.r+std::abs(t)*b.r)/(b.c-b.r));
    }
};
Ball cospi(int j,int n){
    if(j*2>n)return Ball(0)-cospi(n-j,n);
    Ball x=Ball(3.141592653589793,1.e-15)*j/n;
    Ball y=x*x, p=1;
    for(int k=15;k>0;k--)p=1-p*y/(2*k*(2*k-1));
    return p+Ball(0,1.e-26);
}

constexpr int m=9;
int C(int i){return i*(2*i+1);}
int B(int i){return (i+1)*(2*i+1);}
using Row=std::array<Ball,m+1>;

struct Geometry {
    Ball X, s;
    Row c,P,e,theta,J;
    Geometry(Ball x):X(x),s(1-x*x){
        Ball t=x*x;
        theta[m]=1;
        for(int i=m;i>0;--i){
            Ball p=Ball(2*i-1)/(2*i);
            Ball r=i>1?Ball(2*i-2)/(2*i-1):Ball(1);
            theta[i-1]=(t-p*s)*theta[i]+(1+p)*s*t*J[i];
            J[i-1]=r*((p*t-s)*J[i]-(1+p)*theta[i]);
        }
        Ball p=1,q=x;
        P[0]=1;
        for(int i=1;i<=m;++i){
            e[i]=e[i-1]+(4*i-3)*p;
            c[i]=c[i-1]+(4*i-1)*q;
            p=((4*i-1)*x*q-(2*i-1)*p)/(2*i);
            P[i]=p;
            q=((4*i+1)*x*p-2*i*q)/(2*i+1);
        }
    }
};
struct Coef {
    Ball d,z,k,gamma;
    Row A,R,alpha,inv,S,T,end;
    Coef(Ball d):d(d),z(C(m)+d),k(2*m+d),gamma(d*(z-1)/(z*z)){
        for(int i=0;i<=m;++i){
            int j=m-i;
            if(i>0)A[i]=(i==m?Ball(1):d*(z-1)*(4*j+1)/((z-C(i))*(z-B(j))));
            inv[i]=1/(z-B(i-1));
            alpha[i]=k*inv[i];
            S[i]=(z-C(i))/z;
            T[i]=(z-C(i))/std::max(1,2*i);
            end[i]=z*inv[i];
        }
        for(int i=0;i<=m;++i)R[i]=2*i*A[i]-2*(m-i)*A[m-i];
    }
};
Ball point(const Geometry& x,const Geometry& y,const Coef& a){
    Row D,W,V,H,X;
    for(int i=0;i<=m;i++){
        D[i]=(x.theta[i]-a.T[i]*x.s*x.J[i])*a.inv[i];
        W[i]=x.P[i]+x.e[i]*a.inv[i];
        V[i]=y.P[i]+y.e[i]*a.inv[i];
        H[i]=y.theta[i]-a.S[i]*y.P[m];
        X[i]=y.X*(y.theta[i]-a.T[i]*y.s*y.J[i])*a.inv[i];
    }
    Ball A=2*m/a.k, B0=H[m],B1, E,J,K;
    Ball h=2*m, T=2*m*(W[m]-V[m]), Xend=2*m*(a.end[m]-V[m]);
    Ball p,q,r,s;
    for(int i=1;i<m;i++){
        int j=m-i;
        A=A+a.R[i]*D[i]*V[j];
        h=h+a.R[i]*a.alpha[i]*V[j];
        T=T+a.R[i]*W[i]*V[j];
        Xend=Xend+a.R[i]*a.end[i]*V[j];
        B0=B0+a.A[j]*W[i]*H[j];
        B1=B1+a.A[j]*a.alpha[i]*H[j];
        J=J+a.A[j]*D[i]*(y.c[j]*X[m]-H[j]*V[m]);
        K=K+a.A[j]*(W[i]*(y.c[j]*p-H[j]*q)-D[i]*(y.c[j]*r-H[j]*s));
        p=p+a.R[i]*D[i]*X[j];
        q=q+a.R[i]*D[i]*V[j];
        r=r+a.R[i]*W[i]*X[j];
        s=s+a.R[i]*W[i]*V[j];
    }
    E=Ball(0)-2*m*a.d/a.k*D[0]*y.P[m]*(1-V[m]/a.end[m])
             -a.gamma*x.P[m]*y.P[m]*Xend;
    return (A*(h*B0-T*B1)+h*(E+2*m*J+K))/(2*m);
}
#ifndef SCALE
#define SCALE 5
#endif
int main(){
    static_assert(std::numeric_limits<double>::is_iec559);
    constexpr int n=5*m*SCALE, l=3*m*SCALE, d=36*SCALE;
    double bound=0,minval=10,maxval=0,maxerr=0;
    for(int k=0;k<=d;k++){
        Coef a(Ball(1.5)*(1+cospi(k,d)));
        for(int i=0;i<=n;i++){
            Geometry x(cospi(i,2*n));
            for(int j=0;j<=l;j++){
                Geometry y(x.X*cospi(j,2*l));
                Ball v=point(x,y,a);
                double up=std::abs(v.c-2.3125)+v.r;
                if(!(up<1.965)){
                    std::printf("FAIL %d %d %d %.12g %.12g\n",k,i,j,v.c,v.r);
                    return 1;
                }
                bound=std::max(bound,up);
                minval=std::min(minval,v.c-v.r);
                maxval=std::max(maxval,v.c+v.r);
                maxerr=std::max(maxerr,v.r);
            }
        }
    }
    std::printf("PASS m=%d N=(%d,%d,%d) max %.12g range [%.12g, %.12g], max radius %.12g\n",m,n,l,d,bound,minval,maxval,maxerr);
}
