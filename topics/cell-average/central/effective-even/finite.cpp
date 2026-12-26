// C++17 with signed __int128. Assertions and signed overflow traps required.
// See finite.md for the signs, the two fixed scales, and the error argument.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Int=__int128;
using I64=int64_t;
constexpr I64 S=I64(1)<<43, B=I64(1)<<30, V=I64(1)<<38, W=I64(1)<<58;

I64 narrow(Int x) {
    assert(-Int(INT64_MAX)<=x && x<=INT64_MAX);
    return I64(x);
}
Int up(Int x, Int y) {assert(x>=0 && y>0); return (x+y-1)/y;}

// Nonnegative intervals. All intermediate products are checked at run time.
struct Range {
    Int l,h;
    Range(Int lo,Int hi):l(lo),h(hi) {assert(0<=l && l<=h);}
    Range(Int x=0):Range(x*S,x*S) {}
};
Range operator+(Range x,Range y){return {x.l+y.l,x.h+y.h};}
Range operator-(Range x,Range y){return {x.l-y.h,x.h-y.l};}
Range operator*(Range x,Range y){return {x.l*y.l/S,up(x.h*y.h,S)};}
Range operator/(Range x,Range y){
    assert(y.l>0);
    return {x.l*S/y.h,up(x.h*S,y.l)};
}
int C(int j) {return (j+1)*(2*j+1);}

struct Node { I64 t; Range delta; };
int m,n,M;
Range secular(I64 t_,I64 d) {
    Range t(t_,t_),z(M);
    z=z+Range(d,d);
    Range result;
    for(int i=0;i<=m;i++){
        int j=m-i;
        Range A=t*z/(z-t*C(j));
        Range D=Range((4*i+1)*C(j))/(z-C(i))/(z-C(i-1));
        result=result+A*D;
    }
    return result;
}
Node endpoint(I64 t_) {
    if(!t_)return {0,0};
    // Only proposals use binary floating point.
    double lo=0,hi=8,t=double(t_)/S;
    for(int step=0;step<48;step++) {
        double d=(lo+hi)/2,z=M+d,sum=0;
        for(int i=0;i<=m;i++){
            int j=m-i;
            sum+=t*z*(4*i+1)*C(j)/((z-C(i))*(z-C(i-1))*(z-t*C(j)));
        }
        if(sum>1)lo=d;
        else hi=d;
    }
    I64 x=I64(lo*S);
    for(I64 h=1<<18;h<S/16;h*=4) {
        if((x<=h || secular(t_,x-h).l>S) && secular(t_,x+h).h<S)
            return {t_,Range(max(I64(0),x-h),x+h)};
    }
    assert(false); abort();
}

#ifndef AXIS_SHARED_ONLY
struct Coeff {
    I64 lo,hi;
    explicit Coeff(Range x):lo(narrow(x.l)),hi(narrow(x.h)){}
};
struct Weight {
    vector<Coeff> q,u;
    Coeff k{0};
    Int errq=0,errt=0;
    Weight(Node L,Node H){
        Range t(L.t,H.t),d(L.delta.l,H.delta.h),z=M+d;
        Range gap=d+(Range(1)-t)*M;
        Range rho=d*(z-t)/(z-1)/gap;
        rho.h=min(rho.h,Int(S)); // proved a priori
        assert(rho.l<=rho.h);
        Range e=Range(3)*d*(z-t)*(1+Range(1)/z)/
            (Range(1)-Range(6)*t/z)/(z-1)/
            (Range((2*n+1)*(2*n-1))/Range(n*(n-1)))/
            (z-C(m-1))/2;
        assert(e.h<S);
        k=Coeff(rho*(1+Range(1)/z));
        vector<Range> l(m+1);
        l[0]=1;
        for(int i=1;i<=m;i++)l[i]=l[i-1]*(2*i+1)/(2*i);
        Int base=up(Int(V)*M*2*n*n,W)+2;
        for(int j=0;j<=m;j++) {
            Range c;
            if(j==m)c=Range(1)/l[m];
            else {
                int i=m-j;
                Range pref=d*(z-t)/l[m]/(z-C(j));
                c=pref*l[i-1]/(z-t*C(i-1));
                if(j==0)c=c+rho;
                else c=c+pref*l[i]/(z-t*C(i));
            }
            q.emplace_back(c);
            u.emplace_back(c*M/z);
            errq+=c.h*base;
            errt+=c.h*base+u.back().hi*(8*base+2);
        }
    }
};

struct Row { I64 d,t,u; };
struct Basis {
    I64 x;
    vector<Row> rows;
    explicit Basis(I64 x_):x(x_) {
        assert(0<x && x<B);
        Int h=Int(B)*B-Int(x)*x;
        assert(h*4*n*n>=Int(B)*B);
        I64 p=W,q=narrow(Int(x)*W/B),r=0,t=W;
        Int ds=W,ts=0;
        rows.reserve(m+1);
        rows.push_back({V,0,0});
        auto next=[x_](I64 a,I64 b,int i) {
            return narrow(((2*i+1)*Int(b)*x_-Int(i)*a*B)/((i+1)*Int(B)));
        };
        for(int i=1;i<n;i++) {
            I64 y=next(p,q,i),z=next(r,t,i);
            p=q; q=y; r=t; t=z;
            if(i%2==0)continue;
            int j=(i+1)/2;
            ds+=Int(2*i+3)*q;
            ts+=Int(2*i+3)*t;
            Int dV=ds/(W/V);
            Int uV=(Int(C(j))*V-dV)*x*B/(M*h);
            int sign=(j%2 ? -1 : 1);
            rows.push_back({narrow(sign*dV),narrow(sign*(ts/(W/V))),narrow(-sign*uV)});
        }
        assert(int(rows.size())==m+1);
    }
};
struct Signs {I64 x; int q,t;};
struct Dot {
    Int lo,hi;
    Dot(Int err):lo(-err),hi(err){}
    void add(I64 x,Coeff c) {
        lo+=Int(x)*(x>=0 ? c.lo:c.hi);
        hi+=Int(x)*(x>=0 ? c.hi:c.lo);
    }
    int sign() const {return int(lo>0)-int(hi<0);}
};
map<I64,Basis> cache;
long long tests=0,accepted=0,attempts=0;
Signs eval(I64 x,const Weight& weight){
    ++tests;
    auto p=cache.try_emplace(x,x);
    auto& rows=p.first->second.rows;
    Dot a(weight.errq),b(weight.errt);
    for(int j=0;j<=m;j++){
        a.add(rows[j].d,weight.q[j]);
        b.add(rows[j].t,weight.q[j]);
        b.add(rows[j].u,weight.u[j]);
    }
    b.add(x*(V/B),weight.k);
    return {x,a.sign(),b.sign()};
}

bool pair_points(Signs &a,Signs &b,const Weight& weight) {
    // Look for two witnesses with the same Q sign and opposite T signs.
    int desired=a.t;
    while(a.q!=desired || b.q!=desired){
        if(b.x-a.x<=1)return false;
        Signs x=eval((a.x+b.x)/2,weight);
        if(x.t==a.t)a=x;
        else if(x.t==b.t)b=x;
        else {
            auto side=[&](Signs &z) {
                I64 border=x.x;
                while(z.q!=desired){
                    if(abs(z.x-border)<=1)return false;
                    Signs y=eval((z.x+border)/2,weight);
                    if(y.t==z.t)z=y;
                    else border=y.x;
                }
                return true;
            };
            return side(a) && side(b);
        }
    }
    return true;
}

bool cover(Node L, Node H) {
    ++attempts;
    Weight weight(L,H);
    vector<Signs> found;
    Signs left{};
    for(int k=0;k<=2*n+1;k++) {
        double phase=min((k+0.5)*0.7853981633974483,(n+1.5)*1.5707963267948966-1);
        I64 x=I64(B*sin(phase/(n+1.5)));
        Signs cur=eval(x,weight);
        if(!cur.t)continue;
        if(found.empty()) {
            if(cur.q!=1 || cur.t!=-1)return false;
            found.push_back(cur);
        }
        if(left.t && cur.t!=left.t) {
            Signs a=left,b=cur;
            if(!pair_points(a,b,weight))return false;
            found.push_back(a);
            found.push_back(b);
        }
        left=cur;
    }
    if(found.size()!=size_t(n-1))return false;
    if(left.t!=(m%2?-1:1) || left.q!=left.t)return false;
    found.push_back(left);
    // The only acceptance test. The proposed samples need not be equispaced.
    for(int j=0;j<n;j++) {
        if(j && found[j].x<=found[j-1].x)return false;
        if(found[j].q!=((j+1)/2%2?-1:1))return false;
        if(found[j].t!=(j/2%2?1:-1))return false;
    }
    ++accepted;
    return true;
}

void check(Node L, Node H) {
    if(cover(L,H))return;
    if(H.t-L.t<=1) {
        cerr<<"Failed n="<<n<<" at "<<L.t<<'/'<<S<<endl;
        abort();
    }
    Node mid=endpoint((L.t+H.t)/2);
    check(L,mid); check(mid,H);
}

int main(int argc,char**argv) {
    int first=argc>1?atoi(argv[1]):4;
    int last=argc>2?atoi(argv[2]):510;
    assert(first>=4 && first%2==0 && last>=first && last%2==0);
    for(n=first;n<=last;n+=2) {
        m=n/2; M=C(m);
        auto prev=accepted;
        Node middle=endpoint(S/2); check(endpoint(0),middle); check(middle,endpoint(S));
        cout<<n<<" passed "<<accepted-prev<<" intervals, "<<cache.size()<<" samples"<<endl;
        cache.clear();
    }
    cout<<"PASS n="<<first<<","<<first+2<<",...,"<<last<<" with "
        <<accepted<<" intervals and "<<tests<<" test points."<<endl;
}
#endif
