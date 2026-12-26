// Unequal-weight finite projection. Use C++17, binary64 round to nearest,
// no reassociation and -ffp-contract=off. Keep assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <vector>

// Ball arithmetic and the Taylor cosine follow axis/finite/grid.cpp.
// This version allows positive denominators down to .01.
struct Ball {
    double c, r;
    Ball(double x=0): c(x),r(0){}
    Ball(double x,double s): c(x),r(s){}
    static Ball rounded(double x,double s){
        double r=(s+4.e-16*std::abs(x))*1.000000000001+1.e-280;
        assert(std::abs(x)<1.e20 && r>=0 && r<1.e20);
        return {x,r};
    }
    friend Ball operator+(Ball a,Ball b){ return rounded(a.c+b.c,a.r+b.r); }
    friend Ball operator-(Ball a,Ball b){ return rounded(a.c-b.c,a.r+b.r); }
    friend Ball operator*(Ball a,Ball b){
        return rounded(a.c*b.c,a.r*(std::abs(b.c)+b.r)+std::abs(a.c)*b.r);
    }
    friend Ball operator/(Ball a,Ball b){
        assert(b.c>2*b.r && b.c>1e-6);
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
#include <ctime>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
#ifdef __FAST_MATH__
#error Disable fast math
#endif
using B=Ball;
void include(B &a,B b){a.c=max(a.c,abs(b.c));a.r=max(a.r,b.r);}
B expo(B s){assert(abs(s.c)+s.r<=12.1); B q=1;for(int k=82;k>0;k--)q=1+q*s/k;return q+B(0,1e-25);}
int C(int i){return i*(2*i+1);}
int D(int i){return (i+1)*(2*i+1);}
int w(int i){return 4*i+1;}

B secular(B t,B h,int m){
    B z=C(m)+t*h;
    B ans=C(m)/(h*(z-t))-1;
    for(int i=1;i<m;i++){
        int j=m-i;
        ans=ans+t*w(j)*C(i)*z/((z-C(i))*(z-t*D(j))*(z-t*D(j-1)));
    }
    return ans;
}
B root(B t,int m){
    double lo=.5,hi=5;
    for(int step=0;step<44;++step){
        double h=(lo+hi)/2;
        if(secular(t.c,h,m).c>0)lo=h;else hi=h;
    }
    for(double r=1e-11;r<1e-6;r*=4){
        B a=secular(t,lo-r,m), b=secular(t,hi+r,m);
        if(a.c>a.r && b.c < -b.r)return B((lo+hi)*.5,1.1*r);
    }
    abort();
}
struct Node { B x,u,p,c,e,th,q; double scale;};
struct Table {
    vector<Node> g;
    int m,p;
    Node& operator()(int i,int a){return g[i*p+a];}
    Table(int m,int d):g((m+1)*(d+1)),m(m),p(d+1){
        for(int j=0;j<=d;j++){
            B x=cospi(j,2*d),u=cospi(d-j,2*d);
            assert(x.r<=2e-14&&u.r<=2e-14);
            double scale=max(1./(2*m),u.c);
            double X=x.c,U=u.c;
            double a=1,b=0;
            B even,odd;
            B cap(0,1e-13*2*m);
            for(int k=0;k<=2*m;k++){
                if(k%2==0){
                    (*this)(k/2,j)={x,u,a+cap,odd,even,0,0,scale};
                    even=even+(2*k+1)*(a+cap);
                }else odd=odd+(2*k+1)*(a+cap);
                double c=b*k/(k+1),q=X*a-U*c;
                b=U*a+X*c;a=q;
            }
            a=1;b=0;
            for(int k=2*m;k>0;k--){
                if(k%2==0){
                    auto& o=(*this)(k/2,j);o.th=a+cap;o.q=b+cap;
                }
                double q=X*a-U*b;b=(U*a+X*b)*(k-1)/k;a=q;
            }
        }
    }
};
struct Core{
    B L,X,W,Dx,U,H,E,Y;
};
struct Ends { B F,Bx,G1,EE,p,top,T;};
struct Row{
    double l,x,w,d;
};
struct Level {
    vector<Row> X,Y;
    vector<Core> cap;
    vector<Ends> left,right;
    Ends bound;
    int m,p,q;
    Level(Table& xt,Table& yt,B t,bool small):X(xt.p*(xt.m+1)),Y(yt.p*(yt.m+1)+8),
          cap(xt.m+1),left(xt.p),right(yt.p),m(xt.m),p(xt.p),q(yt.p){
        int M=C(m),N=2*m;
        B h=root(t,m),z=M+t*h,g=h*(z-t),r=t*g/(z*z);
        vector<B> A(m+1),V(m+1),U1(m+1),W1(m+1);
        // On the short interval store V_j/t in V, including the limit at zero.
        B s;
        B scale=small?B(1):t;
        A[m]=1;U1[0]=W1[0]=1;
        for(int i=1;i<m;i++){
            int j=m-i;
            A[i]=t*g*w(j)/((z-C(i))*(z-t*D(j)));
            V[j]=scale*g*w(i)/((z-t*C(j))*(z-D(i)));
            s=s+(small?t*V[j]:V[j])*C(j)/(z-D(i-1));
            U1[j]=z/(z-t*D(j-1));W1[i]=z/(z-D(i-1));
        }
        V[m]=scale*g/(z-1)-scale*s;
        B ell=g*((1-t)*M+t*h-1)/(z-1)-((1-t)*M+t*h)*s;
        for(int k=0;k<p;k++){
            Node e=xt(m,k);
            B g1=(small?t*V[m]:V[m])*M+ell,ee,bx;
            for(int i=1;i<=m;i++){
                int j=m-i;
                Node o=xt(i,k);
                B L=A[i]*(o.th-e.p*((z-C(i))/z));
                B Xs=A[i]*o.c*o.scale;
                B W,Dx;
                if(i<m){
                    W=o.p+o.e/(z-D(i-1));
                    Dx=(o.x*o.th+((z-C(i))/(2*i))*o.u*o.q)/((z-D(i-1))*o.scale);
                    g1=g1+(small?t*V[j]:V[j])*C(j)*W;
                    ee=ee+2*j*V[j]*(W1[i]-W)*U1[j];
                }
                bx=bx+L*U1[j];
                X[i*p+k]={L.c,Xs.c,W.c,Dx.c};
                include(cap[i].L,L);include(cap[i].X,Xs);include(cap[i].W,W);include(cap[i].Dx,Dx);
            }
            auto& lc=left[k];
            lc.G1=g1/g;lc.EE=ee*r*e.p/V[m];lc.Bx=bx-1-4*e.x*e.c/(5*M);
            include(bound.G1,lc.G1);include(bound.EE,lc.EE);include(bound.Bx,lc.Bx);
        }
        for(int k=0;k<q;k++){
            Node e=yt(m,k);
            for(int i=1;i<=m;i++){
                int j=m-i;
                Node o=yt(j,k);
                B U=1,H,E,Z;
                if(j>0){
                    U=o.p+t*o.e/(z-t*D(j-1));
                    H=V[j]*o.th/V[m];
                    E=(t*o.x*o.th+((z-t*C(j))/(2*j))*o.u*o.q)/((z-t*D(j-1))*o.scale);
                    Z=V[j]*o.c*o.scale/V[m];
                }
                Y[i*q+k]={U.c,H.c,E.c,Z.c};
                include(cap[i].U,U);include(cap[i].H,H);include(cap[i].E,E);include(cap[i].Y,Z);
            }
            auto& rc=right[k];
            rc.p=e.p;rc.top=((small?t*V[m]:V[m])*e.x*e.c+ell*e.p)/g;rc.T=(small?t*V[m]:V[m])*e.x/(g*e.scale);
            include(bound.p,rc.p);include(bound.top,rc.top);include(bound.T,rc.T);
        }
        B f,a,b,c,d;
        for(int i=1;i<=m;i++){
            auto o=cap[i];
            f=f+o.U*(o.L*(1+a)+o.X*b);
            a=a+o.W*o.H;b=b+o.Dx*o.H;
        }
        for(int i=m-1;i>0;i--){
            auto o=cap[i];
            c=c+o.W*o.Y;d=d+o.Dx*o.Y;
            f=f+o.E*(o.L*c+o.X*d);
        }
        bound.F=(f+bound.EE*bound.p)*bound.G1+bound.Bx*(bound.top+bound.T*c);
    }
    void sample(double* out){
        constexpr int blk=8;
        for(int a=0;a<p;a++){
            auto& lc=left[a];
            for(int b=0;b<q;b+=blk){
                double f[blk]={},w[blk]={},d[blk]={},c[blk]={},e[blk]={};
                int t=min(blk,q-b);
                for(int i=1;i<=m;i++){
                    auto x=X[i*p+a];
                    auto y=Y.data()+i*q+b;
                    for(int l=0;l<blk;l++){
                        f[l]+=y[l].l*(x.l*(1+w[l])-x.x*d[l]);
                        w[l]+=x.w*y[l].x;d[l]+=x.d*y[l].x;
                    }
                }
                for(int i=m-1;i>0;i--){
                    auto x=X[i*p+a];
                    auto y=Y.data()+i*q+b;
                    for(int l=0;l<blk;l++){
                        c[l]+=x.w*y[l].d;e[l]+=x.d*y[l].d;
                        f[l]+=y[l].w*(x.l*c[l]-x.x*e[l]);
                    }
                }
                for(int l=0;l<t;l++){
                    auto& rc=right[b+l];
                    out[a*q+b+l]=(f[l]+lc.EE.c*rc.p.c)*lc.G1.c-lc.Bx.c*(rc.top.c+rc.T.c*c[l]);
                }
            }
        }
    }
};
// Bound the complex extension in a strip. Radii are from the same
// ball implementation as the real certificate.
void strip(int m) {
    int M=C(m),N=2*m;
    B t=B(4*N)/(4*N-1),z=M-5,Z=M+5;
    B s1,s2,s3;
    for(int i=1;i<m;i++){
        int j=m-i;
        s1=s1+t*w(j)*C(i)*Z/((z-C(i))*(z-t*D(j))*(z-t*D(j-1)));
        s2=s2+t*w(i)*C(j)*(Z+t)/((z-t*C(j))*(z-D(i))*(z-D(i-1)));
        s3=s3+t*w(i)*C(j)*(1+B(D(i-1))/(z-D(i-1)))/((z-t*C(j))*(z-D(i)));
    }
    B d=t*M/((z-t)*(1-s1));
    assert(d.c+d.r<4.99);
    B bot=(z-t)/(Z+1)-s2,top=(Z+t)/(z-1)+s2;
    B G1=1+2*s3,G=G1+2*t*top*M/(z-t);
    B g=M/(1-s1),r=t*g/(z*z);
    B bx=0,ee=0,f=0,a=0,b=0,c=0,e=0;
    vector<Core> tab(m+1);
    for(int i=1;i<=m;i++){
        int j=m-i;
        B A=1,V,U=1,W,E,Y,H,Dx;
        if(j>0){
            A=t*g*w(j)/((z-C(i))*(z-t*D(j)));
            V=(Z+t)*w(i)/((z-t*C(j))*(z-D(i))*bot);
            U=1+t*D(j-1)/(z-t*D(j-1));W=1+B(D(i-1))/(z-D(i-1));
            H=V;
            Dx=B(N+1)/(z-D(i-1))+B(1)/(2*i);
            E=t*(N+1)/(z-t*D(j-1))+B(1)/(2*j);
            Y=V*(2*j);
            ee=ee+2*j*V*(2*W)*U;
        }
        B L=4*A,X=A*2*i;
        tab[i]={L,X,W,Dx,U,H,E,Y};
        bx=bx+L*U;
        f=f+U*(L*(1+a)+X*b);
        a=a+W*H;b=b+Dx*H;
    }
    for(int i=m-1;i>0;i--){
        auto o=tab[i];
        c=c+o.W*o.Y;e=e+o.Dx*o.Y;
        f=f+o.E*(o.L*c+o.X*e);
    }
    B upper=(f+r*ee)*G1+(bx+2)*G;
    assert(upper.c+upper.r<999999);
}
using Vec=vector<double>;
// Apply (2I-shift-shift^{-1})/4 with reflection at the endpoints.
void diff(int ds,int n,Vec &x){
    for(size_t i=0;i<x.size();i+=n*ds)
        for(int l=0;l<ds;l++){
            double u=x[i+l+ds];
            for(int j=0;j<n;j++){
                size_t k=i+l+j*ds;
                double v=j==n-1?u:x[k+ds];
                double w=(2*x[k]-(u+v))*.25;
                u=x[k];x[k]=w;
            }
        }
}
struct Samples{
    int p,q,r;
    array<Vec,5> ring;
    Vec loc,xr,yr,tr;
    double err=0,lo=100,high=0;
    double extras[3][3][3]={};
    Samples(int p,int q,int r):p(p),q(q),r(r),loc(p*q),xr(p*q),yr(p*q),tr(p*q){
        for(auto& v:ring)v.resize(p*q);
    }
    Vec& get(int k){
        if(k<0)k=-k;
        if(k>=r)k=2*r-2-k;
        return ring[k%5];
    }
    void check(int k){
        loc=get(k);
        for(double x:loc){assert(abs(x)<10);high=max(high,x);}
        for(int s=0;s<3;s++){
            if(!s)tr=get(k);
            if(s==1)for(int j=0;j<p*q;j++)
                tr[j]=.25*(2*get(k)[j]-(get(k+1)[j]+get(k-1)[j]));
            if(s==2)for(int j=0;j<p*q;j++)
                tr[j]=(6*get(k)[j]-4*(get(k-1)[j]+get(k+1)[j])+(get(k-2)[j]+get(k+2)[j]))/16;
            xr=tr;
            for(int x=0;x<3;x++){
                if(x)diff(q,p,xr);
                yr=xr;
                for(int y=0;y<3;y++){
                    if(y)diff(1,q,yr);
                    if(!s&&!x&&!y)continue;
                    if(max({s,x,y})==2){
                        double &h=extras[s][x][y];
                        for(double v:yr)h=max(h,abs(v));
                    }else{
                        double a=1;
                        for(int i=0;i<s+x+y;i++)a*=2./3;
                        for(int j=0;j<p*q;j++)loc[j]+=a*min(0.,yr[j]);
                    }
                }
            }
        }
        lo=min(lo,*min_element(loc.begin(),loc.end()));
    }
    void pass(int m){
        double e=err+1.7e-5,extra=0;
        double A[]={1,.667,.93},B[]={1,.667,3.15};
        for(int s=0;s<3;s++)for(int x=0;x<3;x++)for(int y=0;y<3;y++)
            if(max({s,x,y})==2)extra+=A[x]*A[y]*B[s]*(extras[s][x][y]+e);
        double margin=lo-extra-6*e;
        printf("m=%d spatial=%dx%d weights=%d peak=%.7f err=%.3g grid=%.6g extra=%.6g margin=%.8f\n",
               m,p,q,r,high,err,lo,extra,margin);
        fflush(stdout);
        assert(margin>.0001);
    }
};
void run(int m,bool small){
    assert(m>=17&&m<=256);
    strip(m);
    int L=7;while(expo(L).c-expo(L).r<2+24*m)L++;
    assert(L<=12);
    int nx=6*m,ny=2*m,nz=small?16:13*L;
    Table xt(m,nx),yt(m,ny);
    Samples g(nx+1,ny+1,nz+1);
    for(int k=0;k<=nz;k++){
        B c= k*2<=nz ? cospi(k,nz) : 0-cospi(nz-k,nz);
        B t=small?(1+c)/8:1/(1+(expo((1-c)*L/2)-1)/(8*m));
        Level v(xt,yt,t,small);
        g.err=max(g.err,v.bound.F.r);
        v.sample(g.get(k).data());
        if(k>=2)g.check(k-2);
    }
    g.check(nz-1);g.check(nz);
    g.pass(m);
}
int main(int argc,char** argv){
    static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
    assert(argc==3||argc==4);
    bool small=argc==4;
    if(small)assert(string(argv[3])=="small");
    int l=atoi(argv[1]),h=atoi(argv[2]);assert(l<=h);
    for(int m=l;m<=h;m++)run(m,small);
}
