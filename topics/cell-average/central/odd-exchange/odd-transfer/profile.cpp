// Run with clang++ -O3 -ffp-contract=off -std=c++20 profile.cpp -o profile
#include <cmath>
#include <cstdio>
#include <algorithm>
#include <limits>
#include <cassert>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
#ifdef __FAST_MATH__
#error Disable fast math
#endif
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
// Enclosures of nonnegative reals. Every operation is inflated on both sides.
// Decimal and integer constants also go through this constructor.
struct I{
    double l,h;
    I(double a,double b):l(a*(1-1e-14)),h(b*(1+1e-14)){
        assert(a>=0&&a<=b&&b<1e90&&(a==0||a>1e-90)&&(b==0||b>1e-90));
    }
    I(double x=0):I(x,x){}
};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator*(I a,I b){return {a.l*b.l,a.h*b.h};}
I operator/(I a,I b){assert(b.l>0);return {a.l/b.h,a.h/b.l};}
I root(I a){return {sqrt(a.l),sqrt(a.h)};}
I sq(I a){return a*a;}
I cap(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I cap(I a,I b,I c){return cap(a,cap(b,c));}
I big(I a,I b){return {max(a.l,b.l),max(a.h,b.h)};}
// Truncated subtraction of nonnegative inputs.
I dif(I a,I b){return {max(0.,a.l-b.h),max(0.,a.h-b.l)};}
// upper bound on -log x, 2^-32 < x <= 1.
// z=2^k x in [1/2,1], -log z is bounded by the first 12 terms and the geometric tail.
I neglog(I x){
    double z=x.l;int k=0;
    while(z<.5){k++;z*=2;}
    assert(k<=32&&z<=1);
    I d=dif(1,z), s=2./13;
    for(int i=12;i>0;i--)s=1./i+d*s;
    return k*.693148+d*s;
}
I T(I a,I x){return cap(1,root(x+3.36/a));}
I tau(I c){return root(1+2/dif(2*c,1));}
I mu(I c){return root(1+4/sq(c));}
I nu(I c){return cap(1,.802*tau(c)/root(c));}
const I E=1./8192, floorStep=1./268435456;
I turn(I c,I e){return e+.34*sq(c*e)+3.03*mu(c)*c*e*e;}
I defect(I c,I x,I e){return c*e*(cap(1./12,e/(6*x))+.261*c*e*neglog(x));}
I reg(I c,I x,I e,I rn){
    return c*e*(.51*rn+cap(1./6,.38/root(c*x))+.261*c*10.1*E*cap(1,2.8/root(c*x)));
}
struct Region {
    I a,b,n;
    Region(I a,I b):a(a),b(b),n(nu(b)){}
    struct Costs{
        I mixed, ends, remain;
    };
    struct Rad {
        I ta,tb,qa,qb,d,Y,Z,K,k,p;
        Rad(I a,I b,I n,I h,I l) {
            ta=T(a,h); tb=T(b,l);
            qa=cap(ta,tau(a)*root(h));
            qb=cap(tb,tau(b)*root(l),1.83*root(b)*l*(1+neglog(l)));
            d=cap(.5*sq(h),h/a,.91*root(h)/(a*root(a)));
            K=2/(h*(1+l));
            k=1/(h*(1+h*l/2));
            p=cap(1,.8/root(a*h));
            Y=n*cap(b*neglog(l),qb/l+K*tb/b);
            Z=b*qb/l+K*tb;
        }
    };
    // Centered-cell comparison on the angular rectangle.
    I compare(I x,I y) const{
        I e=cap(x,y,E);
        I h(big(dif(x,e),2*x/3).l,cap(1,x+e).h);
        I l(big(dif(y,e),2*y/3).l,cap(1,y+e).h);
        I eh=cap(.5,e/h),el=cap(.5,e/l);
        Rad r(a,b,n,h,l), c(a,b,n,x,y);
        I k=r.k,K=r.K;
        I ki=k*(1+1.01*e)*(1+.5*el)/dif(1,eh);
        I dk=k*cap(1.51,6*e+2.01*eh+1.01*el);
        I da=defect(a,h,e),db=defect(b,l,e);
        I dC=db+r.tb*(b*e+turn(b,e));
        I dE0=reg(b,1,e,n)+n*(b*e+2.01*turn(b,e));
        I dE=n*db+r.tb*dE0;
        I rw=cap(1,1.41/root(a*h));
        I dD=h/a*(reg(a,h,e,rw)+.34*sq(a*e)*rw);
        I dR=da+r.ta*(a*e+turn(a,e));
        I rot=.34*sq(b*e);
        I dZ=(K+b*1.002/l)*dC+(1.004*e*K+rot)*b/l*r.qb+2*eh*K*r.tb;
        I dY=(K/b+1/l)*dE+n*(K/b*rot*r.tb+3*e*r.qb/l)+2*eh*r.Y;
        I dx=b*h/l*(n*(cap(1,4.1*e*K)+2.1*el+.2*sq(b*e)+3.1*b*e+db)+dE0);
        dY=cap(dY,dx,n*b*2.17*neglog(l));
        I Zn=1.01*b*cap(r.tb,1.01*tau(b)*root(l),1.86*root(b)*l*(1+neglog(l)))/l+K*r.tb;
        I wt=1/x+1/y;
        I df=c.Z*(c.d*wt+x*c.p)+c.d*(sq(b)*c.tb/y+b*c.qb*c.K+sq(c.K)*c.tb)
            +c.ta*(b*n*c.tb/y+c.Y*(c.K+wt))+a*c.qa*c.Y;
        return dk*(r.ta*r.Y+r.d*r.Z)+e*c.k*df+ki*(dR*r.Y+r.ta*dY+dD*Zn+r.d*dZ+50*E*(r.d+dD)*Zn);
    }
    I ends()const{
        I left=T(a,E)*1.001*b*n+.56;
        I D=cap(.5,1/a,.91/(a*root(a)));
        I right=n*cap(b*10.8,1.83*root(b)*11.8+2.01/b)+D*(1.83*b*root(b)*11.8+2.01);
        return E*(left+1.001*right);
    }
    struct Prefix {I w,x,xh,sw,sx;};
    struct Data {I rowA,rowB,rowC,rowD,rowE, mix;Prefix p;};
    // Ordered cells for the determinant remainder and the discrete exterior.
    Data data(I u,I v,bool ext)const{
        I h=big(2*floorStep,u*dif(1,2*E)), l=big(2*floorStep,v*dif(1,2*E));
        I H=cap(1,u+2*E), D=cap(1,v+2*E);
        I he=big(h,2*E),le=big(l,2*E);
        I K=2/(h*(1+l)), Ke=2/((he+E)*(1+l)), Je=2/((le+E)*(1+h));
        I eh=E/he,el=E/le;
        I kh=(1+1.01*E)*(1+.5*el)/dif(1,eh)/(1+h*l/2);
        I r=4.004*(1+.5*el)*(1+.5*eh)/dif(1,el)/dif(1,eh)*big(.125/le+.251/he,.125/he+.251/le);
        I ta=T(a,H),tb=T(b,D);
        I qa=cap(ta/h,tau(a)/root(h),1.83*root(a)*(1+neglog(h)));
        I qb=cap(tb/l,tau(b)/root(l),1.83*root(b)*(1+neglog(l)));
        I X=Ke*tb+1.01*b*qb, Xn=K*tb+1.01*b*qb;
        I Y=Je*ta+a*qa;
        I W=n*cap(1.17*b*neglog(l),qb+K*tb/b);
        I Wh=cap(n*1.17*b/l,W/h);
        I S=cap(.75*sq(H),.97*root(H+E)/(a*root(a)));
        I Sh=cap(.75*H,S/h);
        I Sxh=cap(1.5/(1+l),K*Sh)*tb+1.01*b*qb*Sh;
        I U=cap(1,.8/root(h*a))+Je*S;
        Prefix p={kh*Wh*ta,kh*Xn*ta/h,kh*Xn*ta,kh*W*Sh,kh*Sxh};
        I mix;
        if(ext){
            // On every retained telescoping step, a*v > 1.
            if(v.h*a.h>0.99999999){
                I dcol=1.001*(1+el)*(1+eh)*(1+.5*eh)*b*n*(1+.667*el)*tb/l;
                mix=1.003*(kh*(1+.5*eh)*(Wh+W/l)+dcol)/(a*root(h));
            }
            mix=mix+1.007*kh*Sh*Xn;
        }
        I z=3.05*sq(E)*r;
        return {z*X*U, z*U*W,z*U*Wh,z*Y*X,z*Y*W,mix,p};
    }
    I tail()const{
        I W1=n*cap(1.17*b*neglog(1/a),tau(b)*root(a)+2.1/b);
        I W2=n*cap(1.17*b*(1+neglog(1/a)),2*tau(b)*root(a)+2.1/b);
        return (6.1*root(E)*b*n+1.27*(W1+W2))/a;
    }
    Costs calc(int m,bool ext)const {
        I mc,rm;
        Region rem=ext?*this:Region(big(1,a*I(.9993,1)),big(1,b*I(.9993,1)));
        struct Bin {I step;Data d;};
        vector<Bin> bins;
        for(int side=0;side<2;side++){
            for(int r=side?2:28;side?r<=28:r>=2;r+=side?1:-1){
                double delta=ldexp(1./m,-r);
                for(int i=0;i<m;i++){
                    int j=side?m-1-i:i;
                    double x=(m+j)*delta,y=(m+j+1)*delta;
                    I u(x,y),v(1-y,1-x);
                    if(side)swap(u,v);
                    if(!ext)mc=mc+delta*compare(u,v);
                    bins.push_back({delta,rem.data(u,v,ext)});
                }
            }
        }
        // The two end panels have no centered cells.
        I z=floorStep;
        bins.insert(bins.begin(),{z,rem.data(I(0,z.h),I(1-z.h,1),ext)});
        bins.push_back({z,rem.data(I(1-z.h,1),I(0,z.h),ext)});
        // Prefix and suffix bounds include the entire current panel.
        I w,x,xh,sw,sx;
        for(auto& [step,d]:bins){
            if(ext)mc=mc+step*d.mix;
            sw=sw+step*d.p.sw;sx=sx+step*d.p.sx;
            rm=rm+step*(d.rowD*sw+d.rowE*sx);
        }
        reverse(bins.begin(),bins.end());
        for(auto& [step,d]:bins) {
            w=w+step*d.p.w;x=x+step*d.p.x;xh=xh+step*d.p.xh;
            rm=rm+step*(d.rowA*(.34+w)+cap(d.rowB*x,d.rowC*xh));
        }
        I ep=1.02*nu(rem.a)*(2.1*sq(E)+rem.b*E*T(rem.b,E));
        return {mc,ext?tail():ends(),rm+ep};
    }
};
int count1,count2;
double worst;
bool run(int a,int A,int b,int B,bool ext,int depth){
    if(b>A)return true;
    ++count1;
    Region r(I(a/128.,A/128.),I(b/128.,B/128.));
    int m=depth<9?4:depth<17?8:32;
    auto [x,y,z]=r.calc(m,ext);
    double cost=(x+y+z).h;
    if(cost<(ext?.354:.1795)){
        ++count2; worst=max(worst,cost);
        return true;
    }
    if((A-a<=1&&B-b<=1)||depth>32){
        printf("fail %.6f %.6f %.7g %.7g %.7g %.7g\n",a/128.,b/128.,x.h,y.h,z.h,cost);
        return false;
    }
    int u=(a+A)/2,v=(b+B)/2;
    if((B-b<=1||A*1LL*b>=a*1LL*B)&&A-a>1)
      return run(a,u,b,B,ext,depth+1)&&run(u,A,b,B,ext,depth+1);
    return run(a,A,b,v,ext,depth+1)&&run(a,A,v,B,ext,depth+1);
}
int main(){
    for(bool ext:{true,false}){
        count1=count2=0;worst=0;
        bool pass=ext
          ?(run(512*128,8192*128,128,1024*128,true,0)&&run(249*128,512*128,128,32*128,true,0))
          :(run(128,250*128,128,32*128,false,0)&&run(128,513*128,32*128,513*128,false,0));
        if(!pass)return 1;
        printf("%s calls %d accepted %d worst %.9g\n",ext?"exterior":"interior",count1,count2,worst);
    }
}
