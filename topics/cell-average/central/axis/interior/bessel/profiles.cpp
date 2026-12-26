struct Wave { double R,I,X,Y; };
static constexpr double pi=3.14159265358979323846264338327950288;
static constexpr double gamma0=0.57721566490153286060651209008240243;
static Wave wave(const double *table, double x, double logx){
    if(x<0.625){
        double P=1,U=0,B=0,V=0,w=1,H=0;
        for(int k=1;k<=16;k++){
            w*=(-x*x)/(k*k);
            H+=1./k;
            P+=w;U+=k*w;B+=H*w;V+=k*H*w;
        }
        const double L=logx+gamma0;
        return {2*(V-L*U)-P,-pi*U,-4*x*(B-L*P),2*x*pi*P};
    }
    const int j=(int)(4*x+0.5);
    const double t=x-0.25*j;
    const double *a=table+74*j;
    double R=a[72],I=a[73],X=0,Y=0;
    for(int k=35;k>=0;k--){
        X=t*X+R;Y=t*Y+I;
        R=t*R+a[2*k];I=t*I+a[2*k+1];
    }
    return {R,I,X,Y};
}
extern "C" void profiles(const double *table, int n, int m, const double *A, const double *logs,
                      const double *nodes,double *r){
    for(int i=0;i<n;i++){
        const double a=A[i];
        const auto z=wave(table,a,logs[i]);
        for(int j=0;j<m;j++){
            const double h=nodes[4*j], t=nodes[4*j+1];
            const auto p=wave(table,a*h,logs[i]+nodes[4*j+2]);
            const auto q=wave(table,a*t,logs[i]+nodes[4*j+3]);
            const double l=h*(1+t), K=2*t/l, W=h/(1+h);
            const double psi=((q.Y*z.R-q.X*z.I)*a+K*(q.I*z.R-q.R*z.I))/(pi*a*a*l);
            double *row=r+i*m+j;
            const int d=n*m;
            row[0]=p.R*W;
            row[d]=p.I*W;
            row[2*d]=p.I/(pi*a*a);
            row[3*d]=psi;
            row[4*d]=(q.X*a+K*q.R)/((1+t)*(1+h));
            row[5*d]=(q.Y*a+K*q.I)/((1+t)*(1+h));
        }
    }
}
