// Unequal-weight finite projection. Use C++17, binary64 round to nearest,
// no reassociation and -ffp-contract=off. Keep assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <vector>

// Ball arithmetic and the Taylor cosine follow axis/finite/grid.cpp.
// This version allows positive denominators down to .01.
struct Ball {
    double c, r;
    Ball(double x=0): c(x),r(0){}
    Ball(double x,double s): c(x),r(s){}
    static Ball rounded(double x,double s){
        double r=(s+4.e-16*std::abs(x))*1.000000000001+1.e-280;
        assert(std::abs(x)<1.e20 && r>=0 && r<1.e20);
        return {x,r};
    }
    friend Ball operator+(Ball a,Ball b){ return rounded(a.c+b.c,a.r+b.r); }
    friend Ball operator-(Ball a,Ball b){ return rounded(a.c-b.c,a.r+b.r); }
    friend Ball operator*(Ball a,Ball b){
        return rounded(a.c*b.c,a.r*(std::abs(b.c)+b.r)+std::abs(a.c)*b.r);
    }
    friend Ball operator/(Ball a,Ball b){
        assert(b.c>2*b.r && b.c>.01);
        double t=a.c/b.c;
        return rounded(t,(a.r+std::abs(t)*b.r)/(b.c-b.r));
    }
};
Ball cospi(int j,int n){
    if(j==0)return 1;
    if(j*2==n)return 0;
    Ball x=Ball(3.141592653589793,1.e-15)*j/n;
    Ball y=x*x, p=1;
    for(int k=15;k>0;k--)p=1-p*y/(2*k*(2*k-1));
    return p+Ball(0,1.e-26);
}

#ifndef ORDER
#define ORDER 9
#endif
constexpr int m=ORDER;
constexpr int C(int i){return i*(2*i+1);}
constexpr int B(int i){return (i+1)*(2*i+1);}
constexpr int w(int i){return 4*i+1;}
constexpr int M=C(m), N=B(m-1);
constexpr int nx=4*(4*m+3), ny=4*(3*m+2);
using Row=std::array<Ball,m+1>;

Ball secular(Ball t,Ball h){
    Ball z=M+t*h;
    Ball ans=M/(h*(z-t))-1;
    for(int i=1;i<m;i++){
        int j=m-i;
        ans=ans+t*w(j)*C(i)*z/((z-C(i))*(z-t*B(j))*(z-t*B(j-1)));
    }
    return ans;
}
double root(double t){
    double lo=.5,hi=5;
    for(int step=0;step<37;++step){
        double h=(lo+hi)/2;
        if(secular(t,h).c>0)lo=h;
        else hi=h;
    }
    Ball a=secular(t,lo-1.e-8), b=secular(t,hi+1.e-8);
    assert(a.c>a.r && b.c < -b.r);
    return (lo+hi)/2;
}

struct Geometry {
    Ball x,u2;
    Row P,e,c;
    struct Transfer { Row theta,J; Ball tau; } normal,modified;
    explicit Geometry(Ball x):x(x),u2(1-x*x){
        Ball t=x*x;
        modified.tau=(u2+Ball(2)/m)/(4*m);
        for(auto a:{&normal,&modified}){
            a->theta[m]=1;
            a->J[m]=(0-2*m)*a->tau;
            for(int i=m;i>0;--i){
                Ball p=Ball(2*i-1)/(2*i);
                Ball r=i>1?Ball(2*i-2)/(2*i-1):Ball(1);
                a->theta[i-1]=(t-p*u2)*a->theta[i]+(1+p)*t*a->J[i];
                a->J[i-1]=r*((p*t-u2)*a->J[i]-(1+p)*u2*a->theta[i]);
            }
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
    bool reversed;
    Ball scale,extra,invtop;
    Row R,V,alpha,xw,yw,xd,yd;
    Coef(Ball t,Ball h,bool rev): reversed(rev){
        Ball z=M+t*h,gamma=h*(z-t);
        Ball r=rev?t:1, s=rev?1:t;
        Ball sum;
        for(int i=1;i<m;++i){
            int j=m-i;
            Ball A=t*gamma*w(j)/((z-C(i))*(z-t*B(j)));
            Ball E=t*gamma*w(i)/((z-t*C(j))*(z-B(i)));
            Ball diff=Ball(1)/(2*w(j))-Ball(1)/(2*w(i))
                +2*t*C(j)/(w(j)*(z-t*C(j)))-Ball(2*C(i))/(w(i)*(z-C(i)));
            Ball diffcoef=t*gamma*w(i)*w(j)*diff/((z-B(i))*(z-t*B(j)));
            R[rev?j:i]=rev?0-diffcoef:diffcoef;
            V[rev?i:j]=rev?A:E;
            sum=sum+E*C(j)/(z-B(i-1));
        }
        Ball pure=t*gamma/(z-1)-t*sum;
        Ball ell=gamma*((1-t)*M+t*h-1)/(z-1)-((1-t)*M+t*h)*sum;
        Ball d=2*m*pure+ell;
        R[0]=rev?0-2*m:0-d;
        R[m]=rev?d:2*m;
        V[m]=rev?1:pure;
        extra=rev?0:ell;
        invtop=1/R[m];
        scale=R[0]*t*gamma/((z-r)*(z-s*N));
        for(int i=0;i<=m;++i){
            Ball gx=z-r*B(i-1),gy=z-s*B(i-1);
            alpha[i]=(z-r*N)/gx;
            xw[i]=r/gx;
            yw[i]=s/gy;
            xd[i]=(z-r*C(i))/(gx*std::max(1,2*i));
            yd[i]=(z-s*C(i))/(gy*std::max(1,2*i));
        }
    }
};

Ball projected(const Geometry& x,const Geometry& y,const Coef& a){
    const auto& f=a.reversed?x.modified:x.normal;
    const auto& g=a.reversed?y.normal:y.modified;
    Ball D0=f.theta[0]*a.xw[0]-f.J[0]*a.xd[0];
    Ball Dm=a.xw[m]-f.J[m]*a.xd[m];
    Ball Em=a.yw[m]-g.J[m]*a.yd[m];
    Ball Wm=x.P[m]+x.e[m]*a.xw[m],Um=y.P[m]+y.e[m]*a.yw[m];
    Ball A=a.R[m]*Dm,B0=a.V[m]+a.extra*g.tau,B1;
    Ball residual=a.R[m]*Wm+a.R[0]*Um;
    Ball J,K,Q,p,q,r,s;
    for(int i=1;i<m;++i){
        int j=m-i;
        Ball W=x.P[i]+x.e[i]*a.xw[i],U=y.P[j]+y.e[j]*a.yw[j];
        Ball D=f.theta[i]*a.xw[i]-f.J[i]*a.xd[i];
        Ball E=g.theta[j]*a.yw[j]-g.J[j]*a.yd[j];
        Ball yc=y.x*y.c[j], T=g.theta[j], v=a.V[j];
        residual=residual+a.R[i]*W*U;
        A=A+a.R[i]*D*U;
        B0=B0+v*T*W;
        B1=B1+v*T*a.alpha[i];
        J=J+v*D*(yc*Em-T*Um);
        Q=Q+v*D*T;
        K=K+v*(W*(yc*p-T*q)-D*(yc*r-T*s));
        p=p+a.R[i]*D*E; q=q+a.R[i]*D*U;
        r=r+a.R[i]*W*E; s=s+a.R[i]*W*U;
    }
    Ball endpoint=a.scale*D0*(y.P[m]-g.tau*y.x*y.c[m]);
    Ball answer=A*(B0-residual*B1*a.invtop)+endpoint-a.R[0]*J+K;
    return a.reversed?answer:answer-x.u2*residual*Q;
}

int boxes,tests,deepest;
double low=1.e99,high=0,maxratio=0;
std::vector<Geometry> xgrid,ygrid;
bool good(Ball t,Ball h,bool rev){
    Coef coef(t,h,rev);
    double lo=1.e99,hi=0;
    int k=0;
    for(auto &x:xgrid)for(int j=0;j<=ny;++j){
        Ball f=projected(x,ygrid[k++],coef);
        lo=std::min(lo,f.c-f.r);
        hi=std::max(hi,f.c+f.r);
        if(!(hi<11*lo))return false;
    }
    low=std::min(low,lo);
    high=std::max(high,hi);
    maxratio=std::max(maxratio,hi/lo);
    return true;
}
void cover(double l,double r,int depth,bool rev){
    assert(depth<25);
    ++tests;
    double a=root(l), b=root(r);
    assert(b>=a);
    Ball h((a+b)/2,(b-a)/2+1.e-7);
    if(good(Ball((l+r)/2,(r-l)/2),h,rev)){
        ++boxes;
        deepest=std::max(depth,deepest);
    }else{
        cover(l,(l+r)/2,depth+1,rev);
        cover((l+r)/2,r,depth+1,rev);
    }
}
int main(){
    static_assert(std::numeric_limits<double>::is_iec559);
    for(int i=0;i<=nx;++i){
        Ball x=cospi(i,2*nx);
        xgrid.emplace_back(x);
        for(int j=0;j<=ny;++j)ygrid.emplace_back(x*cospi(j,2*ny));
    }
    for(int rev=0;rev<2;++rev){
        boxes=tests=deepest=0;
        low=1.e99;high=maxratio=0;
        for(int j=0;j<128;++j)cover(j/128.,(j+1)/128.,7,rev);
        std::printf("PASS m=%d reversed=%d grid=%dx%d boxes=%d tested=%d maxdepth=%d range=[%.8g,%.8g] maxratio=%.9g\n",
           m,rev,nx+1,ny+1,boxes,tests,deepest,low,high,maxratio);
        std::fflush(stdout);
    }
}
