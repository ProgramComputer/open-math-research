// Build with clang++ -O3 -std=c++20 fixed.cpp -o fixed
// Nonnegative intervals. The integer p denotes p / 2^41.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Z = unsigned __int128;
constexpr Z scale = Z(1)<<41;
Z add(Z a,Z b){
    Z z;
    bool overflow=__builtin_add_overflow(a,b,&z);
    assert(!overflow);
    return z;
}
Z mul(Z a,Z b){
    Z z;
    bool overflow=__builtin_mul_overflow(a,b,&z);
    assert(!overflow);
    return z;
}
Z up(Z a,Z b){
    assert(b);
    return add(a/b, Z(a%b!=0));
}
Z floor_root(Z a){
    // Newton iteration from an upper bound.
    if(!a)return 0;
    Z q=1;
    while(q<=a/q)q*=2;
    for(;;){
        Z v=(q+a/q)/2;
        if(v>=q){
            assert(q<=a/q && q+1>a/(q+1));
            return q;
        }
        q=v;
    }
}
struct I{
    Z l,h;
    I(Z a,Z b):l(a),h(b){assert(a<=b);}
    I(unsigned n=0):I(mul(n,scale),mul(n,scale)){}
};
// The rational n/d, rounded outwards.
I r(unsigned n,unsigned d){
    assert(d);
    Z t=mul(n,scale);
    return {t/d,up(t,d)};
}
I operator+(I a,I b){return {add(a.l,b.l),add(a.h,b.h)};}
I operator*(I a,I b){
    return {mul(a.l,b.l)/scale,up(mul(a.h,b.h),scale)};
}
I operator/(I a,I b){
    assert(b.l>0);
    return {mul(a.l,scale)/b.h,up(mul(a.h,scale),b.l)};
}
I root(I a){
    Z l=floor_root(mul(a.l,scale)), q=mul(a.h,scale), h=floor_root(q);
    return {l,h+(h*h!=q)};
}
I sq(I a){return a*a;}
I cap(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I cap(I a,I b,I c){return cap(a,cap(b,c));}
I big(I a,I b){return {max(a.l,b.l),max(a.h,b.h)};}
I dif(I a,I b){return {a.l>b.h?a.l-b.h:0,a.h>b.l?a.h-b.l:0};}
// Enclose an upper bound for -log x. See the accompanying audit.
I neglog(I x){
    Z z=x.l;unsigned k=0;
    assert(z>0);
    while(z<scale/2){k++;z*=2;}
    assert(k<=21&&z<=scale);
    I d(scale-z,scale-z), s=r(2,13);
    for(unsigned i=12;i>0;i--)s=r(1,i)+d*s;
    return k*r(693148,1000000)+d*s;
}
I T(I a,I x){return cap(1,root(x+r(84,25)/a));}
I tau(I c){return root(1+2/dif(2*c,1));}
I mu(I c){return root(1+4/sq(c));}
I nu(I c){return cap(1,r(401,500)*tau(c)/root(c));}
I turn(I c,I e){return e+r(337,1000)*sq(c*e)+r(301,50)*mu(c)*c*e*e;}
// Product defects after conjugation, and regular-vector error
I defect(I c,I x,I e){
    return c*e*(cap(r(1,18),e/(6*x))+r(13,50)*c*e*neglog(x));
}
const I E=r(1,9460);
I reg(I c,I x,I e,I norm){
    return c*e*(r(51,100)*norm+cap(r(1,6),r(37,100)/root(c*x))+
                r(13,50)*c*r(51,5)*E*cap(1,r(14,5)/root(c*x)));
}
struct Costs{
    I dk, direct, shift, ey, ed, ez;
    I total()const{return dk+cap(direct,shift)+ey+ed+ez;}
};
struct Region{
    I a,b,A,B,nb;
    bool first;
    Region(I r,I c,bool fr):a(r),b(c),A(fr?I(1):mu(a)),B(fr?mu(b):I(1)),nb(nu(c)),first(fr){}
    struct Env{
        I row,col,qrow,qcol,pr,d,K,Z,Y,weight;
        Env(const Region&box, I x,I y){
            auto [a,b,A,B,nb,first]=box;
            I logy=neglog(y);
            row=T(a,x); col=T(b,y);
            qrow=cap(row,tau(a)*root(x));
            qcol=cap(col,tau(b)*root(y),r(183,100)*root(b)*y*(1+logy));
            pr=cap(1,r(4,5)/root(a*x));
            d=cap(r(1,2)*sq(x),x/a,r(91,100)*root(x)/(a*root(a)));
            K=2/(x*(1+y));
            Z=B*(b*qcol/y+K*col);
            Y=nb*cap(b*logy,qcol/y+K*col/b);
            weight=1/(x*(1+x*y/2));
        }
    };

    Costs one(I x,I y)const{
        // centered cells occupy x in [eps,1-2eps], e bounds eps there.
        I e=cap(x,y/2,E);
        I h(big(dif(x,e),2*x/3).l,(x+e).h);
        I l(big(dif(y,e),r(3,4)*y).l,(y+e).h);
        I u=h+e;
        Env c(*this,x,y),v(*this,h,l);
        I k=v.weight;
        I ki=k*(1+r(101,100)*e)*(1+r(3,4)*cap(e/l,r(1,3)));
        I dk=k*cap(1,e*(r(3,4)/l+5+r(21,10)/h));
        I ta=T(a,u);
        I da=defect(a,h,e),db=defect(b,l,e);
        I ra=first?I(0):turn(a,e);
        I rb=first?turn(b,e):I(0);
        I de=first?r(201,100)*turn(b,e):(16*e*sq(a*e)+r(61,10)*b*sq(e));
        I dC=B*(db+v.col*(b*e+rb));
        I dE=r(1001,1000)*nb*(db+b*e*v.col)+v.col*(r(1001,1000)*reg(b,1,e,nb)+nb*(r(21,125)*sq(b*e)+de));
        I rw=cap(1,r(141,100)/root(a*h));
        I dD=u/a*(r(1001,1000)*reg(a,h,e,rw)+(r(21,125)*sq(a*e)+16*e*sq(a*e))*rw)+e*u*v.pr;
        I rot=b*e+r(21,125)*sq(b*e);
        I dz=b/l*(dC+rot*B*v.col)+v.K*(dC+r(41,10)*e*B*v.col);
        I dy=(dE+rot*r(1001,1000)*nb*v.col)/l+v.K/b*(dE+r(41,10)*e*r(1001,1000)*nb*v.col);
        I zn=B*(b*cap(v.col,r(1231,1000)*tau(b)*root(l))/l+v.K*v.col);
        if(l.l>=scale/2){
            I dx=r(201,100)*nb*b*e+b*h/l*(nb*(r(41,10)*e+2*e*v.K+2*e/l+r(17,50)*sq(b*e))+dE/v.col+nb*b*2*e);
            dy=cap(dy,dx);
        }
        // integral comparison, one of two bounds for first product
        I L1=1/x+(first?I(1):I(1)/y);
        I DD=c.Z*(c.d*L1+x*c.pr)+B*c.d*(sq(b)*c.col/y+b*c.qcol*c.K+c.col*sq(c.K));
        I dg=b*nb*c.col/y+c.Y*(c.K+L1);
        I dR=A*(da+ta*(a*e+ra)+a*e*cap(ta,tau(a)*root(u)));
        I direct=e*c.weight*(DD+A*(c.row*dg+a*c.qrow*c.Y))+k*v.Y*dR;
        I bottom=big(dif(x,2*e),x/3);
        I deriv=a*ta+cap(ta,tau(a)*root(u))/bottom;
        I rest=A*(da+ta*(r(1,2)*a*e+ra+r(1,8)*sq(a*e)));
        I shift=k*v.Y*(rest+r(21,10)*A*a*sq(e)*deriv)+e*c.weight*(DD+r(5,2)*A*dg*ta);
        return {dk*(A*ta*v.Y+v.d*v.Z),direct,shift,ki*A*ta*dy,ki*dD*zn,ki*v.d*dz};
    }
    I leading()const{
        I ar=first?a:b, br=first?b:a;
        I U=ar*E, V=br*E, X=16*E*sq(a*E);
        I beta=r(501,500)*mu(br)*nu(br), xh=r(5,2)*root(E);
        I z=U*(U*T(ar,E)+xh);
        I total=r(1001,1000)*(10*sq(E)+r(101,100)*mu(br)*br*sq(E)+X*mu(br));
        if(first){
            total=total+r(1001,1000)*beta*2*sq(V)*z+r(51,100)*E*mu(br)
                +nu(ar)*(beta*(5*sq(E)+r(201,100)*sq(V)+r(188,125)*sq(U))
                           +mu(br)*(r(1003,1000)*V*xh+r(151,100)*sq(U)+3*E*sq(V)));
        }else{
            total=total+r(51,100)*E+r(1001,1000)*beta*(z+nu(ar)*(2*sq(E)+r(1501,1000)*sq(U)))
                  +r(1501,1000)*nu(ar)*sq(U)*mu(br);
        }
        return total;
    }
    I ends(Costs &z)const{
        I tail=cap(b*r(19,2),r(183,100)*root(b)*r(21,2)+r(201,100)/b);
        I D=cap(r(1,2),1/a,r(91,100)/(a*root(a)));
        I start=r(1001,1000)*nb*b;
        z.shift=z.shift+r(3,2)*E*A*(start+r(1001,1000)*nb*tail);
        return E*(A*T(a,E)*start+r(27,50)*B)+r(2001,1000)*E*(A*nb*tail+D*B*(r(183,100)*b*root(b)*r(21,2)+r(201,100)));
    }
};

unsigned calls[2],leaves[2];
Z worst[2];
Z calc(unsigned a,unsigned a1,unsigned b,unsigned b1,bool fr,unsigned n){
    Region box(I(r(a,128).l,r(a1,128).h),I(r(b,128).l,r(b1,128).h),fr);
    Costs c;
    // Interior panels in x and reflected panels in y.
    for(int side=0;side<2;++side)for(int k=2;k<=20-side;k++){
        I step=r(1,n<<k);
        assert(step.l==step.h);
        for(unsigned j=0;j<n;j++){
            Z p=(n+j)*step.l, q=(n+j+1)*step.l;
            I u(p,q),v(scale-q,scale-p);
            Costs z=side?box.one(v,u):box.one(u,v);
            c.dk=c.dk+step*z.dk;
            c.direct=c.direct+step*z.direct;
            c.shift=c.shift+step*z.shift;
            c.ey=c.ey+step*z.ey;
            c.ed=c.ed+step*z.ed;
            c.ez=c.ez+step*z.ez;
        }
    }
    I lead=box.leading(),end=box.ends(c);
    return (lead+end+c.total()).h;
}
void run(unsigned a,unsigned A,unsigned b,unsigned B,bool fr,unsigned depth){
    if(b>A)return;
    calls[fr]++;
    unsigned n=depth<8?8:depth<16?16:32;
    Z t=calc(a,A,b,B,fr,n);
    if(mul(1000,t)<145*scale){
        leaves[fr]++;
        worst[fr]=max(worst[fr],t);
        return;
    }
    assert(A-a>1||B-b>1);
    unsigned x=(A+a)/2,y=(B+b)/2;
    if((B-b<=1||A*1ULL*b>=a*1ULL*B)&&A-a>1){
        run(a,x,b,B,fr,depth+1);
        run(x,A,b,B,fr,depth+1);
    }else{
        run(a,A,b,y,fr,depth+1);
        run(a,A,y,B,fr,depth+1);
    }
}
int main(){
    for(bool f:{true,false}){
        run(128,513*128,128,513*128,f,0);
        cout<<(f?"first":"second")<<" calls "<<calls[f]<<" leaves "<<leaves[f]
            <<" bound "<<uint64_t(worst[f])<<"/"<<uint64_t(scale)<<"\n";
    }
}
