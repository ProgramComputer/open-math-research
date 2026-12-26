// C++17, signed __int128 and signed overflow traps. See vertical-finite.md.
#define AXIS_SHARED_ONLY
#include "finite.cpp"

struct Band {
    Int l,h;
    Band(Int lo,Int hi):l(lo),h(hi){assert(lo<=hi);}
    Band(Int x=0):Band(x*S,x*S){}
    Band(Range z):Band(z.l,z.h){}
    Int norm() const {return max(-l,h);}
};
Band operator-(Band a){return {-a.h,-a.l};}
Band operator+(Band a,Band b){return {a.l+b.l,a.h+b.h};}
Band operator-(Band a,Band b){return a+(-b);}
Band operator*(Band a,Band b){
    Int c[]={a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l};
    return {(*min_element(c,c+4))/S-1,(*max_element(c,c+4))/S+1};
}
Band sign_at(Band x,int j) {return (j%2?-x:x);}

struct Signed {
    I64 l,h;
    explicit Signed(Band x):l(narrow(x.l)),h(narrow(x.h)){}
    Int lower(I64 x) const {return Int(x)*(x>=0?l:h);}
    Int norm() const {return max(-l,h);}
};
struct Data {
    Band f0,f2,p;
    vector<Signed> R,D;
    Int deriv0=0,deriv1=0,derivD=0,errR=0,errD=0;
    Data(Node L,Node H){
        Range t(L.t,H.t),delta(L.delta.l,H.delta.h),z=Range(M)+delta;
        Range d=delta+(Range(1)-t)*M;
        Range e=Range(3)*delta*(z-t)*(z+1)/z/
            (Range(1)-Range(6)*t/z)/(z-1)/
            (Range((2*n+1)*(2*n-1))/Range(n*(n-1)))/
            (z-C(m-1))/2;
        assert(e.h<S);
        vector<Range> l(m+1);
        l[0]=1;
        for(int i=1;i<=m;i++)l[i]=l[i-1]*(2*i+1)/(2*i);
        Range u=Range(5)*(Range(1)-Range(3)*t/z)/2;
        Range Fc=(Range(1)-e)*(Range(1)+delta/(n+1));
        Range Fd=e*l[m-1]/l[m]*(Range(1)+(z-C(m-1))/(n-1));
        Band F0=Band(Fc)+Band(Fd)*Band(u-1),F2=-Band(Fd*u);
        D.emplace_back(Band(Range(1)+delta*l[m-1]/l[m]/(z-C(m-1))));
        Band prefix,beta;
        for(int j=1;j<=m;j++){
            int i=m-j;
            Range h=delta*(z-t)/(z-C(i))*l[i]/l[m]*(4*j+1)/(z-t*C(j-1));
            Range q=h/(z-t*C(j));
            Range F=d/(z-t*C(j)); F.h=min(F.h,Int(S));
            if(j==m)F=1;
            assert(F.l<=F.h);
            p=p+sign_at(h*F,j);
            beta=beta+sign_at(l[m]*q,j+m);
            R.emplace_back(sign_at(h,j)-Band(4*j+1)*prefix);
            prefix=prefix+sign_at(t*q,j);
            Int norm=R.back().norm();
            errR+=norm;
            deriv0+=norm*(2*j);
            deriv1+=norm*j*(2*j+1);
            Range c=delta*(z-t)/l[m]/(z-t*C(j));
            c=c*(l[i]/(z-C(i))+(i?l[i-1]/(z-C(i-1)):Range(0)));
            D.emplace_back(sign_at(c,j));
            derivD+=(c*l[j]).h*(2*j+2)*4;
            errD+=c.h;
        }
        f0=Band(1)+beta*F0;
        f2=beta*F2;
        errD=errD*(up(Int(V)*M*n*2,W)+2);
    }
};

constexpr I64 scale=I64(1)<<40;
struct Values {
    vector<I64> P,D;
    I64 last;
    explicit Values(I64 x){
        assert(0<x && x<B);
        I64 a=W,b=narrow(Int(x)*W/B);
        Int ds=W;
        P.reserve(m); D.reserve(m);
        for(int i=1;i<=n;i++) {
            I64 c=narrow(((2*i+1)*Int(b)*x-Int(i)*a*B)/((i+1)*Int(B)));
            if(i%2) {
                P.push_back(c/(W/scale));
                ds+=Int(2*i+3)*c;
                D.push_back(narrow(ds/(W/V)));
            }
            a=b; b=c;
        }
        last=b/(W/scale);
    }
};
map<I64,Values> nodes;
long long accepted=0,boxes=0,visited=0;
I64 sine_length(I64 x){
    Int s=Int(B)*B-Int(x)*x;
    I64 y=I64(sqrt(double(s)));
    while(Int(y)*y>s)--y;
    while(Int(y+1)*(y+1)<=s)++y;
    return y;
}

bool cell(const Data& w,I64 a,I64 b) {
    ++visited;
    I64 x=(a+b)/2;
    if(x==a)return false;
    if(nodes.size()>32000)nodes.clear();
    const Values &f=nodes.try_emplace(x,x).first->second;
    if(b<=B/2){
        Int q=Int(w.D.front().l)*V;
        for(int j=0;j<m;j++)q+=w.D[j+1].lower(f.D[j]);
        q-=w.errD;
        if(q>0 && q>w.derivD*(b-x)*(V/B)) {
            ++boxes; return true;
        }
    }
    if(a){
        Int h=sine_length(b),z=sine_length(x);
        assert(z>0);
        Int dp=up(Int(scale)*(n+1)*B,Int(z)*W)+2;
        Int d0=h?min(w.deriv1,up(w.deriv0*B,h)):w.deriv1;
        Int dN=(n+1)*(n+2)/2;
        if(h)dN=min(dN,up(Int(n+1)*B,h));
        Band r(a*(S/B),b*(S/B));
        Band constant=w.f0+w.f2*(r*r);
        Int lower=Int(scale)*constant.l-w.errR*dp;
        for(int j=0;j<m;j++)lower+=w.R[j].lower(f.P[j]);
        lower-=d0*(b-x)*(scale/B);
        Int rad=dp+dN*(b-x)*(scale/B);
        Band pn((f.last-rad)*(S/scale),(f.last+rad)*(S/scale));
        Int upper=(pn*w.p).h;
        if(lower>0 && a*(lower/scale)>Int(B)*upper) {
            ++boxes; return true;
        }
    }
    return cell(w,a,x) && cell(w,x,b);
}
void check(Node L,Node H){
    Data data(L,H);
    auto prev=boxes;
    if(cell(data,0,B)){
        ++accepted;
        return;
    }
    boxes=prev;
    if(H.t-L.t<=1) {
        cerr<<"Failed n="<<n<<" at "<<L.t<<'/'<<S<<endl;
        abort();
    }
    Node mid=endpoint((H.t+L.t)/2);
    check(L,mid); check(mid,H);
}
int main(int argc,char**argv) {
    int first=argc>1?atoi(argv[1]):4;
    int last=argc>2?atoi(argv[2]):510;
    assert(first>=4 && first%2==0 && last>=first && last%2==0);
    for(n=first;n<=last;n+=2){
        m=n/2; M=C(m);
        auto p=accepted,q=boxes;
        Node middle=endpoint(S/2);
        check(endpoint(0),middle); check(middle,endpoint(S));
        cout<<n<<" passed "<<accepted-p<<" intervals, "<<boxes-q<<" boxes, "<<nodes.size()<<" samples"<<endl;
        nodes.clear();
    }
    cout<<"PASS n="<<first<<" through "<<last<<" even in "
        <<accepted<<" intervals and "<<boxes<<" boxes. Visited "<<visited<<" boxes."<<endl;
}
