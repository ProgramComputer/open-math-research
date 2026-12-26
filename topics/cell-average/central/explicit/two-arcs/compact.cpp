#include "states.hpp"
using A=array<double,4>;
A norm(Col C){
    auto [i,j]=C;
    return {max(max(abs(i.a),abs(i.b))+.5*abs(i.c),max(abs(j.a),abs(j.b))+.5*abs(j.c)),
            max(abs(i.d)+.5*abs(i.e),abs(j.d)+.5*abs(j.e)),abs(j.a),abs(j.d)};
}
struct S{double p,q,d;};
A norm(S x){return {abs(x.p),abs(x.d),abs(x.p)+.5*abs(x.q),abs(x.d)};}

template<class T> T interp(const T& p,const T& q,double a,double b) {
    static_assert(sizeof(T)==sizeof(double)*(sizeof(T)/sizeof(double)));
    using A=array<double,sizeof(T)/sizeof(double)>;
    A x=__builtin_bit_cast(A,p),y=__builtin_bit_cast(A,q);
    for(unsigned i=0;i<x.size();i++)x[i]=a*x[i]+b*y[i];
    return __builtin_bit_cast(T,x);
}
struct Bound { A v,e; };
struct Acc {
    A a={},b={},c={},d={};
    static void get(A& a,A b){for(int h=0;h<4;h++)a[h]=max(a[h],b[h]);}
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
        A e;
        for(int i=0;i<4;i++)e[i]=b[i]+.5*c[i]+2.21*d[i];
        return {a,e};
    }
};
struct Box {double start,width; int steps;double end()const{return start+width*steps;}};
struct Plane {
    Box box;
    int m;
    vector<Col> cols;
    vector<Row> rows;
    vector<Bound> w;
    Plane(Box b,Engine& en,bool column):box(b),m(en.m),w(m){
        int k=box.steps; vector<Acc> sums(m);
        if(column){
            vector<Col> f(9*m);
            cols.resize((k+1)*m);
            for(int i=-10;i<=4*k+11;i++){
                double z=b.start+i*b.width*.25;
                Col* p=&f[((i+18)%9)*m];en.axis<true>(z,p,nullptr,0);
                if(i>=0&&i<=4*k&&!(i&3))copy(p,p+m,&cols[i/4*m]);
                if(i>=-5)for(int j=1;j<m;j++)sums[j].add(&f[j],k,m,i-3);
            }
            for(int j=1;j<m;j++)w[j]=sums[j].finish();
        }else {
            vector<S> f(9*m);
            vector<Row> temp(m);
            rows.resize((k/L+1)*m);
            for(int i=-10;i<=4*k+11;i++){
                double z=b.start+i*b.width*.25;
                int lane=0;Row* p=temp.data();
                if(i>=0&&i<=4*k&&!(i&3)){lane=i/4%L;p=&rows[(i/4/L)*m];}
                en.axis<false>(z,nullptr,p,lane);
                for(int j=1;j<m;j++)f[((i+18)%9)*m+j]={p[j].p[lane],p[j].q[lane],p[j].d[lane]};
                if(i>=-5)for(int j=1;j<m;j++)sums[j].add(&f[j],k,m,i-3);
            }
            for(int j=1;j<m;j++)w[j]=sums[j].finish();
        }
    }
};

struct Lead{double first,second,modF,modR;};
Lead leading(Box x, Box y,int n){
    auto beta=[n](double a){
        double t=max(1.,n*sins(a/n));
        return min(1.,.8*sqrt((2*t+1)/(t*(2*t-1))));
    };
    auto z=[n](double a,double b){
        double w=max(1.,n*sins(a/n));
        return min(1.254/sqrt(n),sq(sins(b/n))*(1.254+.8*log(2*n/w))/sqrt(w));
    };
    double X=coss(x.end()/n),Y=coss(y.end()/n);
    double v=sins(x.end()/n),u=sins(y.end()/n);
    double s=max(1.,n*sins(x.start/n)),r=max(1.,n*sins(y.start/n));
    double p=.8/sqrt(r),q=.8/sqrt(s),a=2./(n*n),l=1+a;
    double m=v<=.5?1.:2.32, g=v<=.5?1.:1.39;
    double d=beta(x.start)/X;
    double J=min(1.,1.83/sqrt(s));
    double f1=2*v*v*l*d*z(y.start,y.end())+p*(l*d*g+m*J);
    double G=(v+1.254*(2*n*v*sqrt(n*v)+sqrt(n*v))/(n*n))/X;
    double f2=2*v*v*l*d*z(y.start,y.end())+p*(d*(6*v*v+6./(n*n))+m*G);
    double first=.53/n+min(f1,f2);
    double second=.51/n+l*beta(y.start)/max(.5,Y)*(z(x.start,x.end())+q*(a+1.51*v*v))
        +q*2.26*v*v*min(1.,1.83/sqrt(r));
    auto mod=[n](double large,double small){
        return 5.74/n*(.474*small*small+(1+1.15)*large*large);
    };
    return {first,second,mod(u,v),mod(v,u)};
}
long long boxes=0,terms=0;
double minimum=1;int worst[3];
void combine(Engine& en,Plane& X,Plane& Y){
    Box x=X.box,y=Y.box;
    int m=en.m,n=en.n,M=en.M;
    if(x.start>=y.end())return;
    Lead head=leading(x,y,n);
    double L=0,H=0,change=0,tilt=0;
    double z=coss(x.end()/n),p=min(1.,.8/sqrt(max(1.,n*sins(x.start/n))));
    A err={},size={};
    for(int i=1;i<m;i++){
        auto a=X.w[i],b=Y.w[i];
        A v={};
        for(int j=0;j<4;j++){
            err[j]+=a.e[j]*(b.v[j]+b.e[j])+a.v[j]*b.e[j];
            v[j]=(a.v[j]+a.e[j])*(b.v[j]+b.e[j]);
            size[j]+=v[j];
        }
        int j=m-i;
        L+=5.74/(M-C(i))*(v[0]+v[1]);
        H+=5.74/(M-C(j-1))*(v[2]+v[3]);
        double g=M-C(j),hx=b.v[2]+b.e[2],dx=b.v[3]+b.e[3];
        change+=5.74/g*en.coeff[i]*(hx*p*2*i*n/g+dx*n*n/g);
        tilt+=max(a.v[1]+a.e[1],a.v[3]+a.e[3])*hx;
    }
    tilt*=19.*p/(n*n);


    double f=0,g=0,h=0,k=0;
    for(int i=0;i<=x.steps;i++){
        double lo=x.start+x.width*(i-1);
        for(int j=0;j<=y.steps;j+=::L){
            if(y.start+y.width*(j+::L)<lo)continue;
            auto [a,b,c,d]=sign(m,&X.cols[i*m],&Y.rows[j/::L*m]);
            terms+=m*::L;
            for(int t=0;t<::L&&j+t<=y.steps;t++){
                if(y.start+y.width*(j+t+1)<lo)continue;
                f=min(f,a[t]);g=min(g,b[t]);h=min(h,c[t]);k=min(k,d[t]);
            }
        }
    }
    ++boxes;
    for(double v:size)assert(v<10);
    assert(head.first<.31 && head.second<.31);
    double lf=head.modF*size[1]+L+err[0]+err[1];
    double lr=head.modR*size[2]+H+(1+head.modR)*change+tilt+err[2]+err[3];
    double F=(.3484-3./n-head.first)*z+min(f,g+.6515*z)-lf;
    double R=(.3484-3./n-head.second)*z+min(h,k+.6515*z)-lr;
    double cost=min(F,R);
    if(cost<minimum){minimum=cost;worst[0]=m;worst[1]=int(8*x.start);worst[2]=int(8*y.start);}
    if(cost<.002){
        printf("%d %6.2f %6.2f F%7.4f R%7.4f losses %.4f %.4f raw %.3f %.3f %.3f %.3f err%.4f %.4f mod%.3f %.3f lead%.3f %.3f size%.2f %.2f %.2f %.2f\n",m,x.start,y.start,F,R,lf,lr,f,g,h,k,err[0]+err[1],err[2]+err[3],lf-err[0]-err[1],lr-err[2]-err[3],head.first,head.second,size[0],size[1],size[2],size[3]);fflush(stdout);abort();
    }
}
int main(int argc,char**argv){
    vector<Box> cols={{1,.125,8},{2,.125,8},{3,.125,8},{4,.25,8},{6,.25,8},{8,.375,22},{16,.5,32},{32,.625,52},{64,.75,86},{128,.875,80},{198,.875,77}};
    vector<Box> rows={{1,.25,4},{2,.25,8},{4,.25,8},{6,.25,8},{8,.5,16},{16,.5,32},{32,.875,36},{63.5,.5,1},{64,1.,64},{128,1.25,56},{198,1.25,54}};
    vector<Box> wideX={{1,.25,4},{2,.25,8},{4,.375,11},{8,.5,16},{16,.75,20},{31,.5,2},{32,.875,36},{63.5,.5,1},{64,1.,64},{128,1.125,89}};
    vector<Box> wideY={{1,.25,12},{4,.5,8},{8,.75,10},{15.5,.5,1},{16,1.,16},{32,1.25,25},{63.25,.75,1},{64,1.5,42},{127,1.,1},{128,1.75,58}};
    clock_t cl=clock();
    assert(argc==4&&atoi(argv[1])>=128&&atoi(argv[2])<=4729&&atoi(argv[3])>0);
    for(int m=atoi(argv[1]);m<=atoi(argv[2]);m+=atoi(argv[3])){
        Engine en(m);vector<Plane> a;
        for(auto& z:(m<256?rows:wideY))a.emplace_back(z,en,false);
        for(auto& z:(m<256?cols:wideX)){
            Plane p(z,en,true);
            for(auto& q:a)combine(en,p,q);
        }
        if(m%32==31){
            printf("m=%d boxes=%lld terms=%lld margin=%.9f at %d %.3f %.3f\n",m,boxes,terms,minimum,worst[0],worst[1]/8.,worst[2]/8.);
            fflush(stdout);
        }
    }
    printf("orders %s %s step %s minimum %.10f at m=%d x=%.3f y=%.3f\n",argv[1],argv[2],argv[3],minimum,worst[0],worst[1]/8.,worst[2]/8.);
    double dt=double(clock()-cl)/CLOCKS_PER_SEC;
    printf("time %.6g terms %lld rate %.5g M/s\n",dt,terms,terms/dt/1e6);
}
