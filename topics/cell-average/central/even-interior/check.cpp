// Even interior projection. Use C++17, binary64 round to nearest,
// no reassociation and -ffp-contract=off. Keep assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <vector>

// Ball arithmetic and the Taylor cosine follow axis/finite/grid.cpp.
// This version allows positive denominators down to 1.e-6.
struct Ball {
    double c, r;
    Ball(double x=0): c(x),r(0){}
    Ball(double x,double s): c(x),r(s){}
    static Ball rounded(double x,double s){
        double r=(s+4.e-16*std::abs(x))*1.000000000001+1.e-280;
        assert(std::abs(x)<1.e24 && r>=0 && r<1.e24);
        return {x,r};
    }
    friend Ball operator+(Ball a,Ball b){ return rounded(a.c+b.c,a.r+b.r); }
    friend Ball operator-(Ball a,Ball b){ return rounded(a.c-b.c,a.r+b.r); }
    friend Ball operator*(Ball a,Ball b){
        return rounded(a.c*b.c,a.r*(std::abs(b.c)+b.r)+std::abs(a.c)*b.r);
    }
    friend Ball operator/(Ball a,Ball b){
        assert(b.c>2*b.r && b.c>1.e-6);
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
#define ORDER 18
#endif
constexpr int n=ORDER,N=n+1,m=n/2;
constexpr int C(int i){return (2*i+1)*(i+1);}
constexpr int w(int i){return 4*i+1;}
constexpr int M=C(m);
using Row=std::array<Ball,m+1>;

Ball secular(Ball t,Ball h){
    Ball z=M+t*h,d=(1-t)*M+t*h;
    Ball a=t*M/((z-1)*d)+z*w(m)/(h*(z-C(m-1))*(z-t))-1;
    for(int i=1;i<m;i++)
        a=a+t*z*w(i)*C(m-i)/((z-C(i))*(z-C(i-1))*(z-t*C(m-i)));
    return a;
}
double root(double t){
    double lo=.5,hi=7;
    for(int it=0;it<38;++it){
        double h=(lo+hi)/2;
        if(secular(t,h).c>0)lo=h;
        else hi=h;
    }
    Ball a=secular(t,lo-1.e-8),b=secular(t,hi+1.e-8);
    assert(a.c>a.r && b.c < -b.r);
    return (lo+hi)/2;
}

struct Geometry {
    Ball x,u,p,po;
    Row P,D,L,J;
    Geometry(Ball X):x(X),u(1-x*x){
        std::array<Ball,N+1> A,Z;
        // Keep local defects. A unit isolated error propagates
        // for j further steps with magnitude at most j+1.
        for(int k=0;k<=1;k++){
            auto &V=k?Z:A;
            V[0]=1-k;V[1]=k?Ball(-1):x;

            double R=V[1].r,S=R;
            for(int i=1;i<N;i++){
                Ball q=((2*i+1)*x*V[i].c-Ball(i)*V[i-1].c)/(i+1);
                R+=q.r;
                S+=R;
                V[i+1]={q.c,S*1.00000001+1.e-250};
            }
        }
        p=A[N];
        po=1;
        Ball F=x;
        for(int i=0;i<=m;i++){
            P[i]=A[2*i];
            D[i]=(i?D[i-1]:Ball(0))+w(i)*P[i];
            F=F+u*w(i)*Z[2*i];
            if(i)po=(w(i)*P[i]-2*i*po)/(2*i+1);
        }
        for(int i=0;i<=m;i++){
            L[i]=u*(p*Z[2*i]-Z[N]*P[i]);
            J[i]=x*(F*P[i]-u*D[m]*Z[2*i]);
        }
    }
};
struct Coef{
    Ball t,z,del,d,a,b,e,h,K,Z,rho;
    Row A,Cp,Ap;
    Coef(Ball T,Ball H):t(T),z(M+t*H),del(t*H),d((1-t)*M+del),a(1/z),b(t/z),
      h(5*(1-3*b)/2),K(Ball((2*n+1)*(2*n-1))/(n*(n-1))),Z(z-C(m-1)),rho(del*(z-t)/((z-1)*d)){
        e=3*del*(z-t)*(1+a)/(2*(1-6*b)*(z-1)*K*Z);
        for(int i=0;i<m;i++){
            int j=m-i;
            A[i]=del*(z-t)*w(j)/((z-C(i))*(z-t*C(j-1)));
            Cp[i]=A[i]/(i?z-t*C(j):d);
            Ap[i]=i?del*(z-t)*w(j)/((z-t*C(i))*(z-C(j-1))*(z-C(j))):w(m)/Z;
        }
    }
};
struct Left {
    Row Phi;
    Ball f0,f2,fb,X0,X2,pc;
    Left(const Geometry& x,const Coef& c) {
        Ball shift=c.a*x.x*x.p;
        for(int i=0;i<=m;i++){
            Phi[i]=(i?Phi[i-1]:Ball(0))+w(i)*(x.L[i]+shift);
            pc=pc+c.Cp[i]*Phi[i];
        }
        f0=x.D[m]+c.del*x.P[m];
        f2=x.D[m-1]+c.Z*x.P[m-1];
        fb=(1-c.e)*f0+c.e*f2;
        X0=1+c.del*x.u/N;
        X2=X0+c.Z*x.u*(2*n-1)/(N*(n-1))*((2*n+1)*x.x*x.x/n-1);
    }
};
struct Right{
    Row L,Y;
    Ball pp,gg,term,lam,damp,ap,wcorr;
    Right(const Geometry& y,const Coef& c,bool deriv){
        Ball ly=c.d/(N*N),r=y.x,rr=r*r;
        Ball norm=deriv?c.d:c.t*rr+ly*c.d*y.u;
        Ball scale=1/norm;
        pp=(deriv?0-y.D[m]:r*y.p-ly*y.u*y.D[m])*scale;
        gg=c.t*y.D[m]+c.d*y.po;
        term=1-2*c.h/(3*(1-c.b))+c.h*rr;
        lam=1-c.e*c.h*y.u;
        damp=4/(4+n*n*rr);
        wcorr=c.rho/(c.t+c.d+c.rho)*damp;
        Ball Sum;
        for(int j=0;j<=m;j++){
            Ball Dr=y.J[j]-c.b*rr*y.D[m];
            Ball B=(deriv?Dr:rr*(y.L[j]+c.b*r*y.p)+ly*y.u*Dr)*scale;
            Sum=Sum+w(j)*B;
            ap=ap+c.Ap[j]*Sum;
            int i=m-j;
            L[i]=j?c.A[i]*y.P[j]+c.t*c.Cp[i]*y.D[j]:Ball(1);
            Y[i]=j?c.A[i]*B+c.t*c.Cp[i]*Sum:B;
        }
    }
};
Ball val(const Geometry& x,const Geometry& y,const Left& l,const Right& r,const Coef& c){
    Ball Q,A,B,P;
    for(int i=0;i<=m;i++){
        A=A+l.Phi[i]*r.L[i];
        B=B+x.D[i]*r.Y[i];
        P=P+l.Phi[i]*r.Y[i];
        Q=Q+x.D[i]*r.L[i];
    }
    Ball rr=y.x*y.x;
    Ball E=(1-c.b)*x.x*(c.del*rr*(l.fb*c.a-1)+c.e*c.h*c.del*rr*y.u*(1-l.f2*c.a)
            -c.e*r.term*c.Z*c.K*x.u*y.u);
    Ball f=l.fb-c.e*c.h*y.u*l.f2;
    Ball X=(1-c.e)*l.X0+c.e*(1-c.h*y.u)*l.X2;
    Ball diff=r.gg-f;
    Ball base=A+X*B+E*x.p*r.pp;
    Ball H=r.lam*(base-f*P-l.pc*diff);
    Ball W=r.lam*(base-r.gg*P-r.wcorr*l.Phi[0]*(diff+r.lam*Q))+X*r.ap*diff;
    Ball s1=(x.u+Ball(1)/(n*n))*rr,s2=y.u+Ball(1)/(n*n);
    return (s1*H+s2*W)/(s1+s2);
}


struct Grid{
 std::vector<Geometry>X,Y;
 int dx=4*n+10,dy=7*n+22;
 double ratio;
 Grid(int p,double t):ratio(t){
    int nx=dx*p/2,ny=dy*p/2;
    for(int i=0;i<=nx;i++)X.emplace_back(cospi(i,2*nx));
    for(int j=0;j<=ny;j++)Y.emplace_back(cospi(j,2*ny));
 }
};
int nbox=0,tries=0;long long steps=0;
bool test(Ball t,Ball h,bool deriv,Grid& g,bool debug=false){
    Coef c(t,h);
    std::vector<Right> r;
    for(auto &y:g.Y) r.emplace_back(y,c,deriv);
    double mn=1.e100,mx=0,ds=0;
    for(auto& x:g.X){
        Left l(x,c);
        int k=0;
        for(auto& y:g.Y){
            Ball f=val(x,y,l,r[k++],c);
            ++steps;
            mn=std::min(mn,f.c-f.r);
            mx=std::max(mx,f.c+f.r);
            ds=std::max(ds,f.r);
            if(!debug && (mn<.001 || mx>g.ratio*mn))return false;
        }
    }
    if(debug)printf("t=%.9g radius=%.3g range=[%.6g, %.6g] width %.6g ratio=%.6g\n",t.c,t.r,mn,mx,ds,mx/mn);
    return mn>.001 && mx<g.ratio*mn;
}

Grid small(3,6.0), middle(4,11.5), fine(7,35.);
bool cover(double L,double R,int level){
    assert(level<31);
    double l=root(L),r=root(R);
    assert(r>=l);
    Ball t((L+R)/2,(R-L)/2),h((l+r)/2,(r-l)/2+1.e-7);
    bool deriv=R<=.25;
    ++tries;
    if((R-L)*M>0.24*((1-R)*M+1))return cover(L,t.c,level+1)&&cover(t.c,R,level+1);
    if(level<=17 && ((1-L)*M>12 || (R-L)*M>1 || R<.75)){
        if(test(t,h,deriv,small)) {++nbox;return true;}
    }else if(level<=17 && (1-R)*M>1.8){
        if(test(t,h,deriv,middle)) {++nbox;return true;}
    }else if(test(t,h,deriv,fine)) {++nbox;return true;}
    return cover(L,t.c,level+1)&&cover(t.c,R,level+1);
}
int main(){
    static_assert(n%2==0 && n>=18 && n<=64 && std::numeric_limits<double>::is_iec559);
    for(int i=0;i<64;i++){
        assert(cover(i/64.,(i+1)/64.,6));
        if(i%8==7 || i>=60){
            printf("n=%d through=%d/64 boxes=%d tried=%d nodes=%lld\n",n,i+1,nbox,tries,steps);
            fflush(stdout);
        }
    }
    puts("PASS");
}
