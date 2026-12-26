#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <vector>

struct Ball {
    double c, r;
    Ball(double x=0): c(x),r(0){}
    Ball(double x,double s): c(x),r(s){}
    static Ball rounded(double x,double s){
        double r=(s+4.e-16*std::abs(x))*1.000000000001+1.e-280;
        assert(std::abs(x)<1.e36 && r>=0 && r<1.e36);
        return {x,r};
    }
    friend Ball operator+(Ball a,Ball b){ return rounded(a.c+b.c,a.r+b.r); }
    friend Ball operator-(Ball a,Ball b){ return rounded(a.c-b.c,a.r+b.r); }
    friend Ball operator*(Ball a,Ball b){
        return rounded(a.c*b.c,a.r*(std::abs(b.c)+b.r)+std::abs(a.c)*b.r);
    }
    friend Ball operator/(Ball a,Ball b){
        assert(b.c>2*b.r && b.c>1e-15);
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

#include <string>
#include <cstdlib>
#include <cstdint>
#include <chrono>
#include <Accelerate/Accelerate.h>
using namespace std;
using B=Ball;
using Vec=vector<double>;
#ifdef NDEBUG
#error Require assertions
#endif
#ifdef __FAST_MATH__
#error Disable fast math
#endif
B sq(B a){return a*a;}
B root(B a){
    assert(a.c>1.e-13 && a.c>2*a.r);
    double x=sqrt(a.c);
    return B::rounded(x,a.r/x);
}
B expb(B x){
    assert(abs(x.c)+x.r<18);
    B s=1;
    for(int i=110;i>0;--i)s=1+x*s/i;
    return s+B(0,1.e-24);
}
int C(int i){return (2*i+1)*(i+1);}
void enclose(B& a,B b){a.c=max(a.c,abs(b.c));a.r=max(a.r,b.r);}
B tail(int m){
    B M=C(m),q=B(49)/10;
    B s=M/((M-1)*q);
    for(int i=1;i<m;i++){
        int j=m-i;
        s=s+M*(4*i+1)*C(j)/((M-C(i))*(M-C(i-1))*(M+q-C(j)));
    }
    return s;
}
// a = M/(M+q), b=q/(M+q), h=delta/t, z=M+delta=M/(1-a*h/M).
B eq(int m,B a,B b,B h){
    B M=C(m),k=4*m+1,z=M/(1-a*h/M),t=a*z/M;
    B s=t*M/((z-1)*b*z)+z*k/(h*(k+t*h)*(z-t));
    for(int i=1;i<m;i++){
        int j=m-i;
        s=s+t*z*(4*i+1)*C(j)/((z-C(i))*(z-C(i-1))*(z-t*C(j)));
    }
    return s-1;
}
B spectral(int m,B a,B b){
    double l=.25,h=10;
    for(int i=0;i<44;i++){
        double x=(l+h)*.5;
        if(eq(m,a.c,b.c,x).c>0)l=x;else h=x;
    }
    for(double v=1e-11;v<.0001;v*=4){
        B y=eq(m,a,b,l-v),q=eq(m,a,b,h+v);
        if(y.c>y.r&&q.c < -q.r)return B(.5*(l+h),1.15*v);
    }
    abort();
}
struct Axis {
    int m,N,p;
    vector<B> s,u,P,H0,H1,DN,q,P0,P1,D;
    Axis(int m,bool vertical):m(m),N(2*m+1){
        vector<pair<int,int>> grid;
        for(int j=0;j<24;j++){
            int freq=2*N+18;
            int dist=min(j,23-j);
            if(!dist)freq+=vertical?(j==0?(5*N+1)/2:(N+1)/2+2*((N+3)/4)):((N+1)/2);
            else freq+=(vertical?2:1)*((24+dist-1)/dist);
            int n=(108*freq+999)/1000;
            for(int i=0;i<n;++i)grid.emplace_back(n*j+i,48*n);
        }
        grid.emplace_back(1,2);
        p=grid.size();
        s.resize(p);u.resize(p);P.resize(p);q.resize(p);DN.resize(p);
        for(auto k:{&D,&H0,&H1,&P0,&P1})k->resize((m+1)*p);
        B base=vertical?root(B(1)-B(1)/(N*N)):B(1);
        for(int c=0;c<p;c++){
            auto [j,n]=grid[c];
            s[c]=cospi(j,n)*base;
            u[c]=cospi(n/2-j,n);
            if(vertical)u[c]=root(sq(u[c])+sq(cospi(j,n)/N));
            B x=s[c],y=u[c];
            assert(x.r<2.e-14&&y.r<2.e-14);
            double X=x.c,Y=y.c;
            double A=1,H=0,last=0;
            B d,e;
            auto entry=[&](double a){return B(a,8.e-14*N);};
            for(int k=0;k<=N;k++){
                B a=entry(A);
                if(k%2==0)d=d+(2*k+1)*a;
                else{
                    D[(k/2)*p+c]=d;
                    e=(2*k-1)*entry(last)/k-((k-1)*e)/k;
                }
                if(k==N){P[c]=a;q[c]=e;DN[c]=d;break;}
                last=A;
                double V=H*k/(k+1);
                H=Y*A+X*V;A=X*A-Y*V;
            }
            double a=1,b=0,f=0,g=1;
            B h;
            for(int k=N;k>=1;k--){
                int off=(k/2)*p+c;
                if(k%2){
                    H0[off]=entry(a);
                    H1[off]=vertical?entry(f):h;
                }else{
                    P0[off]=entry(b)*y/k;
                    P1[off]=entry(g)*(vertical?y:B(1))/k;
                }
                if(!vertical)h=x*h-entry(g);
                double r=X*a-Y*b,v=X*f-Y*g;
                b=(Y*a+X*b)*(k-1)/k;g=(Y*f+X*g)*(k-1)/k;
                a=r;f=v;
            }
        }
    }
};
struct Product{
    int p,q,k;
    Vec x,y,out;
    vector<B> capx,capy;
    B cost;
    Product(int p,int q,int k):p(p),q(q),k(k),x(p*k),y(q*k),out(p*q),capx(k),capy(k){}
    void setx(int i,int j,B b){x[i*p+j]=b.c;enclose(capx[i],b);}
    void sety(int i,int j,B b){y[i*q+j]=b.c;enclose(capy[i],b);}
    void compute(){
        for(int i=0;i<k;i++)cost=cost+capx[i]*capy[i];
        cost.r+=1.e-13*cost.c+1e-240;
        cblas_dgemm(CblasRowMajor,CblasTrans,CblasNoTrans,p,q,k,1.,
                    x.data(),p,y.data(),q,0.,out.data(),q);
    }
};
// A cap bounds each midpoint in absolute value, and its error separately.
struct Cap{
    B b;
    Cap():b(0){}
    Cap(B a):b(a){}
    Cap(double a):b(a){}
    friend Cap operator+(Cap a,Cap d){return a.b+d.b;}
    friend Cap operator-(Cap a,Cap d){return a.b+d.b;}
    friend Cap operator*(Cap a,Cap d){return a.b*d.b;}
};
template<class T> struct Left{
    T us,sp,p,H,x0,ds,xf;
};
template<class T> struct Right{
    T U,V,ek,ek1,lam,beta,J,J0,Jn,E,R1,R2;
};
template<class T> struct Routine{
    T rho,delta,b,c0;
    T operator()(Left<T> a,Right<T> y,T f,T g,T h,T j,T k,T W,T wf,T wr)const{
        T X=a.x0*y.lam+a.xf*y.ek;
        T M=delta*y.lam-a.us*y.ek;
        T bend=b*a.sp*(delta-a.us*y.ek1)-rho*a.H;
        T Ystar=X*y.U+bend*y.beta;
        T E=a.us*bend*y.E*(y.V-(X*a.ds+a.sp*M));
        T F=1-a.sp*M*y.J0+a.H*y.R1-X*y.R2+f+X*g;
        T R=c0*a.x0+a.sp*a.us*y.ek*y.J0+h+X*j-a.sp*M*k;
        return W*(Ystar+E)+wf*F+wr*R;
    }
};
struct Level{
    double err;
    Level(const Axis& x,const Axis& y,B a,B b,Vec& out){
        int m=x.m,n=2*m,N=n+1,p=x.p,q=y.p,k=2*N-1;
        B M=C(m),h0=spectral(m,a,b);
        B z=M/(1-a*h0/M),t=a*z/M,d=b*z,delta=t*h0;
        B ht=B(5)/2*(1-3*t/z),l=(z-t)/(z-1),rho=delta*l/d;
        B Z=k+delta,K=B((2*n-1)*(2*n+1))/(n*(n-1));
        B e=B(3)/2*delta*l*(1+1/z)/((1-6*t/z)*Z*K);
        B W=1/(1+5*a/(M*b));
        B c0=k/Z;
        Product F(p,q,m-1),G(p,q,m-1),H(p,q,m-1),J(p,q,m-1),L(p,q,m-1);
        vector<Left<double>> left(p);
        vector<Right<double>> right(q);
        array<B,7> xc={}; array<B,12> yc={};
        vector<B> Y0(q),Y1(q),Yb(q);
        Vec us(p),vs(q);
        for(int i=0;i<p;i++){
            B u=sq(x.u[i]);
            us[i]=N*N*u.c;
            B U=x.s[i]*x.P[i];
            B X0=1+delta*u/N;
            B Xf=(sq(x.s[i])-B(n)/k)*u/N;
            array<B,7> v={u,U,x.P[i],x.H0[i],X0,x.DN[i],Xf};
            for(int l=0;l<7;l++)enclose(xc[l],v[l]);
            left[i]={u.c,U.c,x.P[i].c,x.H0[i].c,X0.c,x.DN[i].c,Xf.c};
        }
        for(int i=0;i<q;i++){
            B v=sq(y.u[i]),r=y.s[i];
            vs[i]=N*N*v.c;
            B L2=sq(t*r)+sq(d*y.u[i]/N);
            B beta=(t*r*y.P[i]-d*v*y.DN[i]/(N*N))/L2;
            B y0=t*r*r/L2,y1=r*d*y.u[i]/(N*L2);
            Y0[i]=y0;Y1[i]=y1;Yb[i]=beta;
            auto jy=[&](int z){return y0*y.H0[z*q+i]+y1*y.H1[z*q+i];};
            B U=rho*y0,V=t*y.DN[i]+d*y.q[i],E=(v*d/(N*N))/L2/(t+d);
            B R1=rho*d/(d+k*t)*beta*(d+k*(t*r*r-d*v/N));
            B R2=rho*d/(d+k*t)*jy(m-1);
            B ek=e*Z*K*(1-ht*v),ek1=e*Z*K*(1-2*ht/(3*(1-t/z))*v);
            B lam=1-e*ht*v,j0=jy(0);
            array<B,12> f={U,V,ek,ek1,lam,beta,0,j0,0,E,R1,R2};
            for(int l=0;l<12;l++)enclose(yc[l],f[l]);
            right[i]={U.c,V.c,ek.c,ek1.c,lam.c,beta.c,0,j0.c,0,E.c,R1.c,R2.c};
        }
        for(int i=1;i<m;i++){
            int j=m-i;
            B cf=delta*(z-t)*(4*j+1)/((z-C(i))*(z-t*C(j-1)));
            B cg=delta*(z-t)*(4*j+1)/((z-t*C(i))*(z-C(j-1)));
            B ax=1/(z-C(j)),ay=t/(z-t*C(j));
            for(int c=0;c<p;c++){
                int w=j*p+c;
                B s0=x.P0[w]+x.H0[w]*ax;
                B s1=x.P1[w]+x.H1[w]*ax;
                F.setx(i-1,c,x.H0[i*p+c]);
                G.setx(i-1,c,x.D[i*p+c]);
                H.setx(i-1,c,s0);
                J.setx(i-1,c,s1*(N*x.P[c]));
                L.setx(i-1,c,s0);
            }
            for(int c=0;c<q;c++){
                int w=j*q+c;
                B s0=y.P0[w]+y.H0[w]*ay,s1=y.P1[w]+y.H1[w]*ay;
                B A=Yb[c]*(t*y.s[c]*N/y.u[c]*s1-d*s0);
                B R=Y0[c]*s0+Y1[c]*s1;
                B V=cg*(Y0[c]*y.H0[i*q+c]+Y1[c]*y.H1[i*q+c]);
                F.sety(i-1,c,A*cf);
                G.sety(i-1,c,R*cf);
                H.sety(i-1,c,y.D[i*q+c]*cg);
                J.sety(i-1,c,V);
                L.sety(i-1,c,V);
            }
        }
        F.compute();G.compute();H.compute();J.compute();L.compute();
        B top=1-t/z;
        Routine<double> fn{(rho*d).c,delta.c,top.c,c0.c};
        Routine<Cap> bound{rho*d,delta,top,c0};
        Left<Cap> xx{xc[0],xc[1],xc[2],xc[3],xc[4],xc[5],xc[6]};
        Right<Cap> yy{yc[0],yc[1],yc[2],yc[3],yc[4],yc[5],yc[6],yc[7],yc[8],yc[9],yc[10],yc[11]};
        B cap(W.c+1e-10,W.r+1.e-12);
        auto Zc=bound(xx,yy,F.cost,G.cost,H.cost,J.cost,L.cost,cap,cap,cap);
        err=Zc.b.r;
        for(int i=0;i<p;i++){
            auto xi=left[i];
            for(int j=0;j<q;j++){
                int u=i*q+j;
                double w=W.c/(24+us[i]+vs[j]);
                out[u]=fn(xi,right[j],F.out[u],G.out[u],H.out[u],J.out[u],L.out[u],
                          w*(4+us[i]+vs[j]),w*(2+us[i]),w*(2+vs[j]));
            }
        }
    }
};
struct Sweep{
    int k;
    Vec a[5];
    double lo=10,hi=0,tail2=0,err=0;
    Sweep(int d,int s):k(d){for(auto& v:a)v.resize(s);}
    Vec& at(int j){return a[(j<0?-j:(j>k?2*k-j:j))%5];}
    void record(int i){
        auto& c=at(i);auto& b=at(i-1);auto& d=at(i+1);
        auto& u=at(i-2);auto& v=at(i+2);
        for(size_t j=0;j<c.size();j++){
            double f=c[j],g=b[j]+d[j];
            assert(abs(f)<10);
            double d1=(f+f-g)/6,d2=(6*f-4*g+u[j]+v[j])/16;
            lo=min(lo,f+min(0.,d1));hi=max(hi,f+max(0.,d1));
            tail2=max(tail2,abs(d2));
        }
    }
    void report(int m,bool small,int q0,int p,int q){
        double e=err+.00001;
        double cost=3.15*tail2+6*e;
        double margin=lo-cost-.05*(hi+cost);
        printf("m=%d %c q=%d/10 spatial=%dx%d slices=%d low=%.7f high=%.7f fourth=%.3g err=%.3g margin=%.7f\n",
               m,small?'S':'L',q0,p,q,k+1,lo,hi,tail2,err,margin);
        fflush(stdout);
        assert(err<.001&&margin>.0001);
    }
};
void run(int m){
    assert(16<=m&&m<=127);
    B tv=tail(m);
    assert(tv.c+tv.r<.865);
    Axis X(m,false),Y(m,true);
    B M=C(m);
    int q0=56;
    for(;q0>=50;q0--){
        B y=B(q0)/10;
        B e=eq(m,M/(M+y),y/(M+y),y);
        if(e.c-e.r>0)break;
    }
    assert(q0>=50);
    int L=10;while(expb(L).c-expb(L).r<112*M.c)++L;
    assert(L<=16);
    for(bool small:{false,true}){
        int nz=small?42:30*L;
        Sweep s(nz,X.p*Y.p);
        for(int k=0;k<=nz;k++){
            B c=k*2<=nz?cospi(k,nz):0-cospi(nz-k,nz);
            B a,b;
            if(small){
                a=(1+c)/24;
                b=1-a;
            }else{
                B q=(q0-1+expb((1-c)*L/2))/10;
                a=M/(M+q);b=q/(M+q);
            }
            Level l(X,Y,a,b,s.at(k));
            s.err=max(s.err,l.err);
            if(k>=2)s.record(k-2);
        }
        s.record(nz-1);s.record(nz);
        s.report(m,small,q0,X.p,Y.p);
    }
}
int main(int argc,char** argv){
    static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
    assert(argc==3);
    int m=atoi(argv[1]),l=atoi(argv[2]);
    assert(m<=l);
    for(;m<=l;m++)run(m);
}
