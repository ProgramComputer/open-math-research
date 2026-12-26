#include "state.hpp"
#include "remainder.hpp"
using Dp=array<double,2>;
Dp norm(Pair M) {
    auto n=[](Mx m)->Dp{return {max(abs(m.a),abs(m.b))+.5*abs(m.c),abs(m.d)+.5*abs(m.e)};};
    auto a=n(M.zero),b=n(M.inf);
    return {max(a[0],b[0]),max(a[1],b[1])};
}
Dp norm(Dp M){return {abs(M[0]),abs(M[1])};}
template<class T> T interp(const T& p,const T& q,double a,double b) {
    static_assert(sizeof(T)==sizeof(double)*(sizeof(T)/sizeof(double)));
    using A=array<double,sizeof(T)/sizeof(double)>;
    A x=__builtin_bit_cast(A,p),y=__builtin_bit_cast(A,q);
    for(int i=0;i<x.size();i++)x[i]=a*x[i]+b*y[i];
    return __builtin_bit_cast(T,x);
}
struct Bound { Dp v,e; };
struct Acc {
    Dp a={},b={},c={},d={};
    static void get(Dp& a,Dp b){a[0]=max(a[0],b[0]);a[1]=max(a[1],b[1]);}
    template<class T> void add(T* f,int k,int step,int i){
        auto fetch=[&](int j){return f[(j+18)%9*step];};
        {
            T x=fetch(i), p=interp(fetch(i-1),fetch(i+1),.5,.5);
            T q=interp(fetch(i-2),fetch(i+2),.5,.5);
            T u=interp(x,p,.5,-.5);
            T v=interp(interp(x,p,.375,-.5),q,1.,.125);
            if(i>=0&&i<=4*k){
                if((i&3)==0)get(a,norm(x));else{
                    double w=.25*(i&3);
                    get(b,norm(interp(x,interp(fetch(i-i%4),fetch(i+4-i%4),1-w,w),1.,-1.)));
                }
                get(c,norm(u));
            }
            get(d,norm(v));
        }
    }
    Bound finish()const{
        return {a,{b[0]+.5*c[0]+2.21*d[0],b[1]+.5*c[1]+2.21*d[1]}};
    }
};
struct Box {double start,width; int steps;double end()const{return start+width*steps;}};
struct Plane {
    Box box;
    int m;
    vector<Pair> cols;
    vector<Rw> rows;
    vector<Bound> w;
    Plane(Box b,Engine& en,bool column):box(b),m(en.m),w(m){
        int k=box.steps; vector<Acc> sums(m);
        if(column){
            vector<Pair> f(9*m);
            cols.resize((k+1)*m);
            for(int i=-10;i<=4*k+11;i++){
                double z=b.start+i*b.width*.25;
                Pair* p=&f[((i+18)%9)*m];en.column(z,p);
                if(i>=0&&i<=4*k&&!(i&3))copy(p,p+m,&cols[i/4*m]);
                if(i>=-5)for(int j=1;j<m;j++)sums[j].add(&f[j],k,m,i-3);
            }
            for(int j=1;j<m;j++)w[j]=sums[j].finish();
        }else {
            vector<Dp> f(9*m);
            vector<Rw> temp(m);
            rows.resize((k/L+1)*m);
            for(int i=-10;i<=4*k+11;i++){
                double z=b.start+i*b.width*.25;
                int lane=0;Rw* p=temp.data();
                if(i>=0&&i<=4*k&&!(i&3)){lane=i/4%L;p=&rows[(i/4/L)*m];}
                en.row(z,p,lane);
                for(int j=1;j<m;j++)f[((i+18)%9)*m+j]={p[j].r[lane],p[j].s[lane]};
                if(i>=-5)for(int j=1;j<m;j++)sums[j].add(&f[j],k,m,i-3);
            }
            for(int j=1;j<m;j++)w[j]=sums[j].finish();
        }
    }
};
long long calls=0,terms=0;
double minimum=1;int worst[3];
void combine(Rest& rest, Engine& en,Plane& X,Plane& Y){
    Box x=X.box,y=Y.box;
    int m=en.m,n=2*m;
    if(x.start>=y.end())return;
    double err0=0,err1=0,p1=0,p2=0,ep=0,er=0;
    for(int j=1;j<m;j++){
        Bound p=X.w[j],q=Y.w[j];
        auto err=[&](int i){return p.e[i]*(q.v[i]+q.e[i])+p.v[i]*q.e[i];};
        err0+=err(0);err1+=err(1);
        double a=(p.v[0]+p.e[0])*(q.v[0]+q.e[0]),b=(p.v[1]+p.e[1])*(q.v[1]+q.e[1]);
        p1+=a;p2+=b;
        ep+=(a+b)*(3./(C(m)-B(m-j))+6./(C(m)-B(m-j-1)));
        er+=(a+b)*3./(C(m)-C(j));
    }
    double mo=0,mo0=0,mr=0,mr0=0,ms=0;
    bool shortbox=m<320&&x.end()<=6&&y.start<12;
    double k=.127*x.end()+.001;
    for(int i=0;i<=x.steps;i++){
        double lb=x.start+x.width*(i-1);
        for(int j=0;j<=y.steps;j+=L){
            if(y.start+y.width*(j+L)<lb)continue;
            auto [o,o0,r,r0,t]=shortbox?scoreAngles<true>(k,m,&X.cols[i*m],&Y.rows[j/L*m]):(x.start>=8?scoreAngles<false,true>(k,m,&X.cols[i*m],&Y.rows[j/L*m]):scoreAngles<false>(k,m,&X.cols[i*m],&Y.rows[j/L*m]));
            terms+=m*L;
            for(int k=0;k<L&&j+k<=y.steps;k++){
                if(y.start+y.width*(j+k+1)<lb)continue;
                mo=min(mo,double(o[k]));mo0=min(mo0,double(o0[k]));mr=min(mr,double(r[k]));mr0=min(mr0,double(r0[k]));ms=min(ms,double(t[k]));
            }
        }
    }
    ++calls;
    double xm=coss(x.end()/n);
    double beta=10./n*p2;
    double tilt=6*sins(x.end()/n)/xm/n*(p1+p2);
    if(shortbox)mr=max(mr,min(ms,.8*mr+.2*mr0+.6557*.2*xm));
    double margin=.3443*xm-max({-mo+ep+tilt,-mo0+ep+tilt-.6557*xm,-mr+er,-mr0+er-.6557*xm})-beta-err0-err1;
    double rem=rest.run(x.start,x.end(),y.start,y.end(),margin-.004);
    double cost=margin-rem;
    assert(p1<4&&p2<4);
    if(cost<minimum){minimum=cost;worst[0]=m;worst[1]=int(8*x.start);worst[2]=int(8*y.start);}
    if(cost<.0020){
    printf("m %d x %5.2f y %5.2f cost %7.4f rem %6.4f err %6.4f %6.4f mags %6.3f %6.3f penalties %6.4f %6.4f %6.4f %6.4f mo %6.3f %6.3f mr %6.3f %6.3f\n",m,x.start,y.start,cost,rem,err0,err1,p1,p2,beta,tilt,ep,er,mo,mo0,mr,mr0);
    fflush(stdout);abort();
    }
}
int main(int argc,char**argv){
    vector<Box> cols={{1.25,.125,3},{1.625,.125,3},{2,.125,8},{3,.125,8},{4,.25,8},{6,.25,8},{8,.375,22},{16,.5,32},{32,.75,43},{64,.875,74},{128,1.,45}};
    vector<Box> rows={{3,.25,4},{4,.25,2},{4.5,.25,2},{5,.25,2},{5.5,.25,2},{6,.25,8},{8,.5,16},{16,.5,32},{32,1.,32},{64,1,64},{128,1.5,30}};
    vector<Box> wideX={{1.25,.25,3},{2,.25,8},{4,.375,11},{8,.5,16},{16,.625,26},{32,.875,37},{64,1.,64},{128,1.125,40}};
    vector<Box> wideY={{3,.5,2},{4,.5,8},{8,.5,16},{16,1,16},{32,1.125,28},{63.5,.5,1},{64,1.5,42},{127,1,1},{128,2.,23}};
    clock_t cl=clock();
    assert(argc==4&&atoi(argv[1])>=129&&atoi(argv[2])<=4095&&atoi(argv[3])>0);
    for(int m=atoi(argv[1]);m<=atoi(argv[2]);m+=atoi(argv[3])){
        Engine en(m);Rest r(m);vector<Plane> a;
        for(auto& z:(m<512?rows:wideY))a.emplace_back(z,en,false);
        for(auto& z:(m<512?cols:wideX)){
            Plane p(z,en,true);
            for(auto& q:a)combine(r,en,p,q);
        }
        if(m%32==31){
            printf("m=%d boxes=%lld terms=%lld margin=%.9f at %d %.3f %.3f\n",m,calls,terms,minimum,worst[0],worst[1]/8.,worst[2]/8.);
            fflush(stdout);
        }
    }
    printf("orders %s %s step %s minimum %.10f at m=%d x=%.3f y=%.3f\n",argv[1],argv[2],argv[3],minimum,worst[0],worst[1]/8.,worst[2]/8.);
    double dt=double(clock()-cl)/CLOCKS_PER_SEC;
    printf("time %.6g terms %lld rate %.5g M/s\n",dt,terms,terms/dt/1e6);
}
