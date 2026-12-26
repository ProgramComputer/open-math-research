// Backward radial transfers and regular forward solution. Requires signed
// 128-bit products and arithmetic right shift (C++20).
#include <cstdint>
#include <cassert>
#include <cmath>
using I=int64_t;
using W=__int128;
constexpr I one=I(1)<<60;
static inline I mult(I a,I b){ return (W(a)*b)>>60; }
static inline double realval(I a){return double(a)*0x1p-60;}
struct Step{
    I d,r;
    Step(I from,I to,I angle) : d((W(to-from)*angle)/64),
         r((W(to-from)*one)/from) {
        assert(std::abs(d)<=one*1.32 && std::abs(r)<=one*.011);
    }
    template<bool regular> void apply(I& p,I& q) const {
        // p'=a q, q'=q/x-a p in the backward transfer.
        // p'=-a q, q'=a p-q/x in the forward regular solution.
        constexpr int sign=regular?-1:1;
        I a=p,b=q,c=0;
        assert(std::abs(a)<=one*1.01 && std::abs(b)<=one*1.01);
        for(int j=0;j<32;j++){
            I w=sign*mult(d,b)/(j+1);
            I u=((W(sign-j)*r*b)>>60);
            I v=(u-sign*mult(d,a)-sign*mult(d,mult(r,c)))/(j+1);
            assert(std::abs(v)<3*one && std::abs(w)<3*one);
            p+=w; q+=v;
            c=a;a=w;b=v;
        }
    }
};
extern "C" void fillstate(int n, int k,int start,int stop,const I *x,const I *freq,double *terminal,double *out){
    const int width=stop-start+1;
    const int size=width*n;
    for (int i=0;i<n;i++){
        const I b=freq[i];
        assert(32<=b && b<=522*64);
        I p=one, q=W(b)*x[0]/128;
        assert(x[0]<=4000000);
        for(int j=1;j<=k;j++){
            Step(x[j-1],x[j],b).apply<true>(p,q);
            if(start<=j && j<=stop)
                out[i*width+j-start]=realval(x[j])*realval(q)/(b/64.);
        }
        terminal[i]=realval(p);
        terminal[n+i]=realval(q);
        I h=one,v=0,l=0,w=one;
        for(int j=k-1;j>=start;j--){
            Step s(x[j+1],x[j],b);
            s.apply<false>(h,v); s.apply<false>(l,w);
            if(j<=stop){
                double *row=out+i*width+j-start;
                row[size]=realval(h);row[2*size]=realval(l);
                row[3*size]=realval(v);row[4*size]=realval(w);
            }
        }
    }
}
