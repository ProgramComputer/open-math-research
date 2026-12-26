#include <cstdio>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <limits>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
#ifdef __FAST_MATH__
#error Disable fast math
#endif
static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
struct I {
    double a,b;
    I(double x,double y):a(x*(1-1e-14)),b(y*(1+1e-14)){
        assert(0<x&&x<=y&&y<1e20&&x>1e-28);
    }
    I(double x=1):I(x,x){}
    friend I operator+(I x,I y){return {x.a+y.a,x.b+y.b};}
    friend I operator-(I x,I y){return {x.a-y.b,x.b-y.a};}
    friend I operator*(I x,I y){return {x.a*y.a,x.b*y.b};}
    friend I operator/(I x,I y){return {x.a/y.b,x.b/y.a};}
    friend I root(I x){return {sqrt(x.a),sqrt(x.b)};}
};
I sq(I x){return x*x;}
int C(int i){return i*(2*i+1);}
int B(int i){return (i+1)*(2*i+1);}
I c0=.25, v=.968, pi0=3.14159;
I amp(int i){return root(sq(1+I(.25)/i)+(1+sq(c0))/(16*sq(i*v)));}
I tr(int j){return root(1+2/((4*j+1)*v-1));}
I val(int i){return 1/root(pi0*i*v);}
struct Entry{I A,V,L,K,P,Q;};
struct Record{double worst=0;int where=0;};
Record rec[3];
void verify(int m,int mode){
    int M=C(m);I t=mode==1?.99:1;
    I u=.99;
    I s1=1.e-21,s2=1.e-21,s3=1.e-21,sd=1.e-21;
    for(int i=1;i<m;i++){
        int j=m-i;
        s1=s1+t*(4*j+1)*C(i)*M/(M-C(i))/(M-t*B(j))/(M-t*B(j-1));
        s2=s2+t*(4*i+1)*C(j)*M/(M-t*C(j))/(M-B(i))/(M-B(i-1));
        I df=I(M)*(4*i-1)/(M-C(i))/(M-C(i-1));
        I dg=I(M)*(4*j-1)/(M-C(j))/(M-C(j-1));
        I d=I(2*i+1)/(4*i-1)*(M-C(i-1))/(M-B(i))-.5-I(M-C(i))*(M-C(i-1))/M/M/(4*i-1);
        sd=sd+df*dg*d;
        if(mode==2){
            I term=u*(4*j+1)*C(i)*(M+3)/(M+3-C(i))/(M+3-u*B(j))/(M+3-u*B(j-1));
            s3=(i>1?s3+term:term);
        }
    }
    I c1=1/(1-s1),c2=1/(1-s2),c3=1/(1-s3);
    assert(s1.b<.6557&&s2.b<.6557&&sd.b<.0085&&sd.b*m<1.1);
    I vm=val(m), r=amp(m)+I(3)/M;
    I z1=1e-21,z2=1e-21,z3=1e-21,z4=1e-21,z5=1e-21;
    I f=1e-21,g=1e-21,err=1e-21;
    vector<Entry> a(m);
    double lower=1;
    for(int i=1;i<m;i++){
        int j=m-i;
        I A=c1*t*M*(4*j+1)/(M-C(i))/(M-t*B(j));
        I V=c2*M*(4*i+1)/(M-t*C(j))/(M-B(i));
        I L=root(I(i)/m)*(amp(i)+val(i)*(1-I(C(i))/(M+3)));
        I W=val(i),U=val(j),K=root(I(j)/m)*tr(j);
        I P=A*L*U,Q=V*W*amp(j)*root(I(j)/m);
        z1=z1+A*L*U;
        z2=z2+vm*r*V*K/root(I(i)/m);
        z3=z3+A*L*U*f;
        f=f+V*W*K;
        z5=z5+c1/M*sq(vm)*2*V*(2*j)*M/(M-B(i-1))*M/(M-B(j-1));
        a[i]={A,V,L,K,P,Q};
        if(mode==2){
            I aa=c3*u*M*(4*j+1)/(M+3-C(i))/(M+3-u*B(j));
            I y=aa*root(I(i)/m)/root(I(3.142)*j);
            lower=min(lower,y.a);
            err=err+I(.57)/m+I(.58)/i+I(.29)/j+I(2*j)*1.34/(M-B(j-1));
        }
    }
    for(int i=m-1;i>0;i--){
        g=g+a[i].Q; // update the suffix
        z4=z4+a[i].P*g;
    }
    I total=I(3)/M+z1+z2+z3+z4+z5;
    if(mode==2)total=total-I(lower)*(.74*I(m-1)-err);
    if(total.b>rec[mode].worst)rec[mode]={total.b,m};
    if(total.b>=.999){
        printf("fail %d %d %.7g\n",m,mode,total.b);fflush(stdout);abort();
    }
}
int main(){
    for(int m=129;m<=4095;m++){
        if(m<168){verify(m,1);verify(m,2);}else verify(m,0);
    }
    for(int s=0;s<3;s++)printf("region %d worst %.10f m=%d\n",s,rec[s].worst,rec[s].where);
}
