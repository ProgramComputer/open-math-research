// Independent interval calculation of the odd projection estimates, 2026-12-26.
// Requires Boost headers. Nonnegative enclosures with 64 binary fractional bits.
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z = boost::multiprecision::checked_uint256_t;
using std::max;
using std::min;
const Z one = Z(1) << 64;
struct B {
    Z lo, hi;
    B(Z l, Z h) : lo(l), hi(h) { assert(l<=h); }
    B(unsigned x = 0) : B(one*x,one*x) {}
};
Z up(Z a,Z b) { return (a+b-1)/b; }
B operator+(B x,B y) {return {x.lo+y.lo,x.hi+y.hi};}
B operator*(B x,B y) {return {(x.lo*y.lo)>>64,(x.hi*y.hi+(one-1))>>64};}
B operator/(B x,B y) {assert(y.lo>0);return {(x.lo*one)/y.hi,up(x.hi*one,y.lo)};}
B pos(B x,B y) {return {max(x.lo,y.hi)-y.hi,max(x.hi,y.lo)-y.lo};}
B sq(B x) {return x*x;}
B low(B x,B y) {return {min(x.lo,y.lo),min(x.hi,y.hi)};}
B low(B x,B y,B z) {return low(low(x,y),z);}
B high(B x,B y) {return {max(x.lo,y.lo),max(x.hi,y.hi)};}
B hull(B x,B y) {return {x.lo,y.hi};}
B operator""_b(const char* s) {
    unsigned a=0,b=1; bool frac=false;
    for(;*s;s++) {
        if(*s=='.') { frac=true; continue; }
        assert(*s>='0' && *s<='9');
        a=10*a+unsigned(*s-'0');
        if(frac)b*=10;
    }
    return B(a)/b;
}
Z isqrt(Z a) {
    if(!a)return 0;
    Z n=Z(1)<<((boost::multiprecision::msb(a)+2)/2);
    for(;;){
        Z t=(n+a/n)/2;
        if(t>=n)break;
        n=t;
    }
    assert(n*n<=a && (n+1)*(n+1)>a);
    return n;
}
B root(B x) {return {isqrt(x.lo*one),1+isqrt(x.hi*one)};}
// On [1/2,1], -log x = 2*atanh((1-x)/(1+x)). Enclose the series
// after the term in t^15 by 9*t^17/(8*17) before doubling.
B small_log(B x){
    assert(2*x.lo>=one && x.hi<=one);
    B t=pos(1,x)/(1+x), q=t*t;
    B a=B(9)/(8*17);
    for(unsigned k=15;k>0;){
        a=B(1)/k+q*a;
        if(k==1) break;
        k-=2;
    }
    return {0,(2*t*a).hi};
}
const B ln2=small_log(.5_b);
B L(B x){
    Z z=x.lo;
    assert(z>0 && z<=one);
    unsigned k=0;
    while(z*2<one){k++; z*=2;}
    return {0,(k*ln2+small_log({z,z})).hi};
}
const B E=B(1)/8192, end_width=B(1)/(1u<<28);
B T(B c,B q){return low(1,root(q+3.36_b/c));}
B tau(B c){return root(1+2/pos(2*c,1));}
B nu(B c){return low(1,.802_b*tau(c)/root(c));}
B envelope(B c,B q,B t){
    return low(t/q,tau(c)/root(q),1.83_b*root(c)*(1+L(q)));
}
B kern(B h,B l){return 1/(1+h*l/2);}
B kappa_growth(B e,B eh,B el){return (1+1.01_b*e)*(1+el/2)/pos(1,eh);}
B regular(B a,B h){return low(h*h/2,h/a,.91_b*root(h)/(a*root(a)));}
B turn(B a,B e){return e+.34_b*sq(a*e)+3.03_b*root(1+4/sq(a))*a*e*e;}
B transfer(B a,B h,B e){return a*e*(low(B(1)/12,e/(6*h))+.261_b*a*e*L(h));}
B regerr(B a,B h,B e,B norm){
    B t=root(a*h);
    return a*e*(.51_b*norm+low(B(1)/6,.38_b/t)+.261_b*a*10.1_b*E*low(1,2.8_b/t));
}
struct Panel {
    B x,y,mass;
};
struct Running {
    // Upper-index integrals, then lower-index integrals.
    B w,x,weighted_x,dw,dx;
};
struct Outer {
    B scale,X,U,Y,W,Wh,mix;
    Running inner;
};
Outer ordered(B R,B S,Panel p,bool exterior){
    B n=nu(S);
    auto lower=[](B u){return high(2*end_width,u*pos(1,2*E));};
    auto upper=[](B u){return low(1,u+2*E);};
    B h=lower(p.x),l=lower(p.y),H=upper(p.x),G=upper(p.y);
    B bh=high(h,2*E),bl=high(l,2*E),eh=E/bh,el=E/bl;
    B k0=kern(h,l)*kappa_growth(E,eh,el);
    B er=4.004_b*(1+el/2)*(1+eh/2)/(pos(1,eh)*pos(1,el))
               *high(.125_b*eh+.251_b*el,.251_b*eh+.125_b*el);
    B Ta=T(R,H),Tb=T(S,G),Qa=envelope(R,h,Ta),Qb=envelope(S,l,Tb);
    B K=2/(h*(1+l)),Ke=2/((bh+E)*(1+l)),Je=2/((bl+E)*(1+h));
    B X=Ke*Tb+1.01_b*S*Qb, Xn=K*Tb+1.01_b*S*Qb, Y=Je*Ta+R*Qa;
    B D=low(.75_b*sq(H),.97_b*root(H+E)/(R*root(R)));
    B U=low(1,.8_b/root(R*h))+Je*D;
    B W=n*low(1.17_b*S*L(l),Qb+K*Tb/S);
    B Wh=low(W/h,n*1.17_b*S/l),Dh=low(D/h,.75_b*H);
    B DXh=low(K*Dh,1.5_b/(1+l))*Tb+1.01_b*S*Qb*Dh;
    B mix;
    if(exterior) {
        mix=1.007_b*k0*Dh*Xn;
        if((R*p.y).hi>=one){
            B col=1.001_b*(1+el)*(1+eh)*(1+eh/2)*(1+.667_b*el)*S*n*Tb/l;
            mix=mix+1.003_b*(k0*(1+eh/2)*(Wh+W/l)+col)/(R*root(h));
        }
    }
    B mass=p.mass*k0;
    Running inner={mass*Wh*Ta,mass*Xn*Ta/h,mass*Xn*Ta,mass*W*Dh,mass*DXh};
    return {3.05_b*E*er*p.mass,X,U,Y,W,Wh,p.mass*mix,inner};
}
B ordered_integral(B R,B S,const std::vector<Panel>& panels,bool exterior){
    B acc=1.02_b*nu(R)*(2.1_b*sq(E)+S*E*T(S,E));
    std::vector<Outer> rows;
    Running sum;
    for(Panel p:panels){
        Outer o=ordered(R,S,p,exterior);
        rows.push_back(o);
        sum.dw=sum.dw+o.inner.dw;
        sum.dx=sum.dx+o.inner.dx;
        acc=acc+o.mix+o.scale*o.Y*(o.X*sum.dw+o.W*sum.dx);
    }
    while(!rows.empty()){
        Outer o=rows.back();rows.pop_back();
        sum.w=sum.w+o.inner.w;sum.x=sum.x+o.inner.x;
        sum.weighted_x=sum.weighted_x+o.inner.weighted_x;
        acc=acc+o.scale*o.U*(o.X*(.34_b+sum.w)+low(o.W*sum.x,o.Wh*sum.weighted_x));
    }
    if(exterior){
        B n=nu(S),m=L(1/R);
        B A=1.17_b*S,B0=tau(S)*root(R);
        B W1=n*low(A*m,B0+2.1_b/S), W2=n*low(A*(1+m),2*B0+2.1_b/S);
        acc=acc+(6.1_b*root(E)*S*n+1.27_b*(W1+W2))/R;
    }
    return acc;
}
B integral_ends(B a,B b){
    B n=nu(b),D=regular(a,1);
    B start=1.001_b*n*b*T(a,E)+.56_b;
    B tail=n*low(10.8_b*b,1.83_b*root(b)*11.8_b+2.01_b/b)
        +D*(1.83_b*b*root(b)*11.8_b+2.01_b);
    return E*(start+1.001_b*tail);
}
struct Integrand {
    B Ta,Tb,qa,qb,K,d,k,Y,Z;
    Integrand(B a,B b,B n,B h,B l){
        Ta=T(a,h);Tb=T(b,l);
        qa=low(Ta,tau(a)*root(h));
        qb=low(Tb,tau(b)*root(l),1.83_b*root(b)*l*(1+L(l)));
        K=2/(h*(1+l));d=regular(a,h);
        k=kern(h,l)/h;
        Y=n*low(b*L(l),qb/l+K*Tb/b);
        Z=b*qb/l+K*Tb;
    }
};
B center_error(B a,B b,B n,B h,B l,B e){
    Integrand c(a,b,n,h,l);
    B K=c.K, eh=low(.5_b,e/h),el=low(.5_b,e/l),r=.34_b*sq(b*e);
    B Pb=transfer(b,l,e),A=turn(b,e);
    B dR=transfer(a,h,e)+c.Ta*(a*e+turn(a,e)),dC=Pb+c.Tb*(b*e+A);
    B initial=regerr(b,1,e,n)+n*(b*e+2.01_b*A),dE=n*Pb+c.Tb*initial;
    B norm=low(1,1.41_b/root(a*h));
    B dD=h/a*(regerr(a,h,e,norm)+.34_b*sq(a*e)*norm);
    B Zn=1.01_b*b*low(c.Tb/l,1.01_b*tau(b)/root(l),1.86_b*root(b)*(1+L(l)))+K*c.Tb;
    B dZ=(K+1.002_b*b/l)*dC+(1.004_b*e*K+r)*b*c.qb/l+2*eh*K*c.Tb;
    B direct=(K/b+1/l)*dE+n*(K*r*c.Tb/b+3*e*c.qb/l)+2*eh*c.Y;
    B local=b*h/l*(n*(low(1,4.1_b*e*K)+2.1_b*el+.2_b*sq(b*e)+3.1_b*b*e+Pb)+initial);
    B dY=low(direct,local,2.17_b*n*b*L(l));
    B dk=c.k*low(1.51_b,6*e+2.01_b*eh+1.01_b*el);
    B dprod=dR*c.Y+c.Ta*dY+dD*Zn+c.d*dZ+50*E*(c.d+dD)*Zn;
    return dk*(c.Ta*c.Y+c.d*c.Z)+c.k*kappa_growth(e,eh,el)*dprod;
}
B midpoint(B a,B b,Panel p){
    B x=p.x,y=p.y,e=low(E,x,y),n=nu(b);
    Integrand c(a,b,n,x,y);
    B w=1/x+1/y;
    B Dz=sq(b)*c.Tb/y+b*c.qb*c.K+sq(c.K)*c.Tb;
    B Dy=b*n*c.Tb/y+c.Y*c.K;
    B derivative=c.k*(c.Z*(c.d*w+x*low(1,.8_b/root(a*x)))+c.d*Dz+
                     c.Ta*(Dy+w*c.Y)+a*c.qa*c.Y);
    auto center=[e](B x){return hull(high(2*x/3,pos(x,e)),low(1,x+e));};
    return p.mass*(e*derivative+center_error(a,b,n,center(x),center(y),e));
}
std::vector<Panel> partition(unsigned m){
    std::vector<Panel> left;
    B z=hull(0,end_width);
    left.push_back({z,pos(1,z),end_width});
    for(int k=28;k>=2;k--){
        B width=B(1)/(1u<<k)/m;
        for(unsigned j=m;j<2*m;j++){
            B x=hull(j*width,(j+1)*width);
            assert(x.lo==left.back().x.hi);
            left.push_back({x,pos(1,x),width});
        }
    }
    assert(2*left.back().x.hi==one);
    auto all=left;
    for(auto it=left.rbegin();it!=left.rend();++it){
        all.push_back({it->y,it->x,it->mass});
    }
    B total;
    for(auto p:all)total=total+p.mass;
    assert(total.lo==one && total.hi==one);
    return all;
}
B cost(B a,B b,bool ext,unsigned m){
    const auto panels=partition(m);
    if(ext)return ordered_integral(a,b,panels,true);
    B s=integral_ends(a,b);
    for(size_t i=1;i+1<panels.size();++i)s=s+midpoint(a,b,panels[i]);
    auto radius=[](B x){return high(1,hull(.9993_b*x,x));};
    return s+ordered_integral(radius(a),radius(b),panels,false);
}
unsigned calls,accepted;
Z worst;
void cover(unsigned a,unsigned A,unsigned b,unsigned Bmax,bool ext,unsigned depth=0){
    if(b>A)return;
    // Tighten against the angular diagonal before splitting.
    a=max(a,b);Bmax=min(Bmax,A);
    calls++;
    B row=hull(a,A)/128,col=hull(b,Bmax)/128;
    unsigned m=depth<8?4:(depth<16?8:16);
    Z bound=cost(row,col,ext,m).hi;
    if(bound<(ext?.354_b:.1795_b).lo){
        accepted++;worst=max(worst,bound);
        return;
    }
    assert((A-a>1 || Bmax-b>1) && depth<36);
    if((Bmax-b<=1 || Z(A)*b>=Z(Bmax)*a) && A-a>1){
        unsigned mid=max(a+1,isqrt(Z(a)*A).convert_to<unsigned>());
        cover(a,mid,b,Bmax,ext,depth+1);
        cover(mid,A,b,Bmax,ext,depth+1);
    } else {
        unsigned mid=max(b+1,isqrt(Z(b)*Bmax).convert_to<unsigned>());
        cover(a,A,b,mid,ext,depth+1);
        cover(a,A,mid,Bmax,ext,depth+1);
    }
}
int main(){
    assert(ln2.hi<(.693148_b).lo);
    for(bool ext : {true,false}){
        calls=accepted=0;
        worst=0;
        if(ext){
            cover(249*128,512*128,128,32*128,true);
            cover(512*128,8192*128,128,1024*128,true);
        } else {
            cover(128,250*128,128,32*128,false);
            cover(32*128,513*128,32*128,513*128,false);
        }
        std::cout<<(ext?"exterior":"interior")<<" calls "<<calls<<" accepted "<<accepted
                 <<" bound "<<worst<<"/"<<one<<std::endl;
    }
}
