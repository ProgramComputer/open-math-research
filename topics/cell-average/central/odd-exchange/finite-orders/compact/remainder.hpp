double T(double A,double h){return sqrt(min(1.,h+3.336/A));}
double tau(double Y){return sqrt(1+2/(2*Y-1));}
double nu(double Y){return min(1.,.8*tau(Y)/sqrt(Y));}
double logbound(double q){
    int n=0;
    while(q<.5){q*=2;n++;}
    double s=2./13,d=1-q;
    for(int i=12;i>0;i--)s=1./i+d*s;
    return n*.693148+d*s;
}
struct Elt {double h,l,R,J,K,V,L,H;};
struct Val {double X,W,D,U,ta;};
struct Rest {
    int n,m,M;
    vector<Elt> z;
    vector<Val> w;
    Rest(int m):n(2*m),m(m),M(C(m)),z(m),w(m){
        double row=0,low=0;
        for(int j=1;j<m;j++){
            int i=m-j;
            double h=double(j)/m,l=double(i)/m;
            double V=double(M)*(4*i+1)/(M-C(j))/(M-B(i));
            double I=double(M)*(4*i+1)*(4*j+1)/(M-B(i))/(M-B(j));
            double a1=2.*C(i)/(4*i+1)/(M-C(i));
            double b1=2.*C(j)/(4*j+1)/(M-C(j));
            double c1=.5/(4*j+1)-.5/(4*i+1);
            double r=I*(max(abs(c1+b1),abs(c1-a1))+1e-14);
            z[j]={h,l,r,1./(M-B(j-1)),1./(M-B(i-1)),V,logbound(l),logbound(h)};
            row+=2.907*r*M/(M-B(i-1))/(M-B(j-1));
            double t=C(j)*sq(3.2/n)/2;
            double p=1-t+(1-1./C(j))*sq(t)/4-sq(t)*t/36;
            low+=2.905*double(M)*(4*j+1)/(M-C(i))/(M-B(j))*C(i)*max(0.,-p)/(M-B(j-1));
        }
        assert(row<.016&&low<.086);
    }
    double raw(double b,double B1,double a,double A1){
        double lo=n*sins(b/n)-1e-8,hi=n*sins(B1/n)+1e-8;
        double A=n*sins(a/n)-1e-8,H=n*sins(A1/n)+1e-8;
        double u=hi/n,v=A/n;
        double x=sqrt(1-u*u),y=sqrt(1-v*v);
        double d=u/x/n,e=sqrt(1-sq(lo/n))*n*n/lo;
        double ta0=tau(A),tb0=tau(lo);
        double nx=nu(lo),ny=nu(A);
        double r1=0,r2=0,r3=0,px=0,pw=0,pd=0;
        for(int j=1;j<m;j++){
            int i=m-j;
            auto [h,l,r,J,K,V,L,Kh]=z[j];
            double ta=T(A,h),tb=T(lo,l);
            double qa=min(sqrt(h),H*h*Kh);
            double qb=min(tb0/sqrt(l),1+hi*L);
            double k=1-2*i*K;
            double X=max(qb,min(K*e*tb+k*qb,tb*sqrt(sq(K*e)+sq(k/l))));
            double W=min(1.17*hi*L,X);
            double D=max(d*qb,min(K*tb+k*d*qb,tb*sqrt(sq(K)+sq(k*d/l))));
            double S=min(double(C(j)),min(.97*sqrt((2*j+1)/(v*v*v)),n/v*ta*ny));
            double U=min(1.,.8/sqrt(h*A))+J*S*y;
            double Y=J*ta+qa*H/n/(2*j);
            r1+=r*U*D;
            r3+=r*Y*min(D*px,D*pw+W*pd);
            px+=V*X*S;pw+=V*W*S;pd+=V*D*S;
            w[j]={X,W,D,U,ta};
        }
        px=pd=pw=0;
        for(int j=m-1;j>=1;j--){
            auto [X,W,D,U,ta]=w[j];
            double V=z[j].V;
            r2+=z[j].R*U*min(D*px,D*pw+W*pd);
            px+=V*X*ta;pw+=V*W*ta;pd+=V*D*ta;
        }
        return 1.05*ny*(1./M+u/x*T(lo,1./n))+1.08*r1+3.1*nx*(r2+r3);
    }
    double run(double b,double B1,double a,double A1,double target,int lim=8){
        if(b>=A1)return 0;
        B1=min(B1,A1);a=max(a,b);
        double cur=raw(b,B1,a,A1);
        if(lim==0||cur<target)return cur;
        if(B1/b>A1/a){
            double mid=(B1+b)*.5;
            return max(run(b,mid,a,A1,target,lim-1),run(mid,B1,a,A1,target,lim-1));
        }
        double mid=(A1+a)*.5;
        return max(run(b,B1,a,mid,target,lim-1),run(b,B1,mid,A1,target,lim-1));
    }
};
