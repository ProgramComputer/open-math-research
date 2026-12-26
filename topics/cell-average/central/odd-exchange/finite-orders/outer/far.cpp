#include <cstdio>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <limits>
#include <vector>
#include <cstdlib>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
#ifdef __FAST_MATH__
#error Disable fast math
#endif
static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
static double sq(double x){return x*x;}
static int C(int i){return i*(2*i+1);}
static int B(int i){return (i+1)*(2*i+1);}
static double T(double r,double h){return sqrt(min(1.,h+3.336/max(.5,r)));}
static double tau(double a){return a<1?2.5:sqrt(1+2/(2*a-1));}
static double nu(double a){return min(1.,.8*tau(a)/sqrt(max(.5,a)));}
static double logbound(double q){
    int p=0;
    while(q<.5){p++;q*=2;}
    double d=1-q,s=2./13;
    for(int i=12;i>=1;i--)s=1./i+d*s;
    return .693148*p+d*s;
}
struct Entry {
    double h,l,Ke,Je,V,r,c,pi,oi,var,L,top;
};
struct Run{
    double W,X,D,U,ta,q,S,Cx,Cw;
};
Entry rows[4100];
Run a[4100];
int m,N,M;
static long long cases=0,terms=0;
void init(int deg){
    m=deg;N=2*m;M=C(m);
    for(int j=1;j<m;j++){
        int i=m-j;
        double h=double(j)/m,l=double(i)/m;
        double V=double(M)*(4*i+1)/(M-C(j))/(M-B(i));
        double I=double(M)*(4*i+1)*(4*j+1)/(M-B(i))/(M-B(j));
        double a1=2.*C(i)/(4*i+1)/(M-C(i));
        double b1=2.*C(j)/(4*j+1)/(M-C(j));
        double c1=.5/(4*j+1)-.5/(4*i+1);
        double r=I*(max(abs(c1+b1),abs(c1-a1))+1e-14);
        double c=V*(2*j)*(2*j+1)/(4*j+1);
        double var=1;
        if(i>1){
            double a=double(4*i-3)/(4*i+1)*(2*j+2)*(2*j+3)/(4*j+5)*(4*j+1)/(2*j)/(2*j+1);
            var=max(1-a*(M-B(i))/(M-B(i-2)),a*(M-C(j))/(M-C(j+1))-1)+1e-13;
        }
        rows[j]={h,l,1./(M-B(i-1)),1./(M-B(j-1)),V,r,c,sqrt(double(N)/(2*j+1)),1./i,var,logbound(l),1.+1./(4*i-2)};
    }
    rows[m]={};
}
constexpr double start=160;
double worst=0,stock=0;
int at=0;
double run(double lo,double hi,bool trace=false){
    ++cases;terms+=m;
    double A=max(start,lo),B=lo;
    double u=hi/N,v=A/N;
    double x=sqrt(max(.0625,1-u*u));
    double y=sqrt(max(.0,1-v*v));
    double wy=y, zb=sqrt(1-sq(lo/N));
    double d=u/x/N,yn=min(y,x)*d;
    double e=lo>0?zb*N*N/lo:1e40;
    double ta0=tau(A),tb0=tau(B);
    double nx=nu(B),ny=nu(A);
    double rem1=0, rem2=0, rem3=0, mix=0, sec=0;
    double px=0,pw=0,pxd=0;
    double tel=1e40,ts=0;
    for(int j=1;j<m;j++){
        int i=m-j;
        auto [h,l,Ke,Je,V,r,c,pi,oi,var,L,top]=rows[j];
        double ta=T(A,h),tb=T(B,l);
        double qa=min(ta,ta0*sqrt(h));
        double qb=min(tb0/sqrt(l),1+hi*L);
        double k=1-2*i*Ke;
        double X=max(qb,min(Ke*e*tb+k*qb,tb*sqrt(sq(Ke*e)+sq(k/l))));
        double W=min(1.17*hi*L,X);
        double D=max(d*qb,min(Ke*tb+k*d*qb,tb*sqrt(sq(Ke)+sq(k*d/l))));
        double Dy=max(yn*qb,min(wy*Ke*tb+k*yn*qb,tb*sqrt(sq(wy*Ke)+sq(k*yn/l))));
        double S=min(double(C(j)),min(.97*sqrt((2*j+1)/(v*v*v)),N/v*ta*ny));
        double U=min(1.,.8/sqrt(h*A))+Je*S*wy;
        double Y=Je*ta+qa/(2*j);
        double m1=nx*ta;
        double m2=1.043*Dy*S;
        double ma=min(W*m1+m2,sqrt(sq(X*m1)+sq(m2)));
        mix+=V*ma;
        sec+=V*m2;
        rem1+=r*U*D;
        rem3+=r*Y*min(D*px,D*pw+W*pxd);
        px+=V*X*S;pw+=V*W*S;pxd+=V*D*S;
        if(j==1)ts=c*sqrt(double(N))*W;
        double current=ts+pi*c*W;
        ts+=pi*(c*var*W+rows[j+1].c*hi*oi*top*tb);
        a[j]={W,X,D,U,ta,r,S,current,V*W*ta};
    }
    px=pw=pxd=0;
    for(int j=m-1;j>=1;j--){
        auto [W,X,D,U,ta,r,S,current,VWt]=a[j];
        double V=rows[j].V;
        tel=min(tel,current*ta0/A+pw);
        rem2+=r*U*min(D*px,D*pw+W*pxd);
        px+=V*X*ta;pw+=VWt;pxd+=V*D*ta;
    }
    double end=1.05*ny*(1./M+u/x*T(B,1./N));
    double rem=1.08*rem1+3.1*nx*(rem2+rem3)+end;
    double total=1.001*min(mix,sec+nx*tel)+rem;
    assert(total>0&&total<1e20);
    if(trace)printf("m=%d S=[%.7g %.7g] mix %.6g tel %.6g rem %.6g (%.6g %.6g %.6g %.6g) total %.9g\n",m,lo,hi,mix,sec+nx*tel,rem,rem1,rem2,rem3,end,total);
    return total;
}
void verify(double a,double b){
    double q=run(a,b);
    if(q<.34399){
        if(worst<q){worst=q;at=m;stock=a;}
        return;
    }
    if(b-a<.0001){run(a,b,true);fflush(stdout);abort();}
    verify(a,(a+b)/2);verify((a+b)/2,b);
}
int main(){
    for(int t=129;t<=4095;t++){
        init(t);
        double limit=min(1024.,.96825*N);
        verify(0,1);
        for(double a=1;a<limit;a*=2)verify(a,min(2*a,limit));
    }
    printf("R>=160 cases %lld terms %lld worst %.10g at m=%d S>=%.9g\n",cases,terms,worst,at,stock);
}
