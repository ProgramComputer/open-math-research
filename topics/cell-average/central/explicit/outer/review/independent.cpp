// Independent binary fixed-point evaluation of the two mixed bounds.
// All scalar operations are upper enclosures. Comparisons use integers.
#ifdef NDEBUG
#error Assertions are part of the calculation
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <vector>

using Int = long long;
using Big = __int128;
constexpr Int one = Int(1) << 40, mesh = 128;

Int store(Big x) {
    assert(x >= 0 && x < (Big(1)<<63));
    return Int(x);
}

Int plus(Int x, Int y) { return store(Big(x)+y); }
Int mul(Int x, Int y) { return store((Big(x)*y+one-1)>>40); }
Int scale(Int x, Int n, Int d) {
    assert(n >= 0 && d > 0);
    return store((Big(x)*n+d-1)/d);
}
Int ratio(Int n, Int d) { return scale(one,n,d); }

Int sqrt_up(Int x) {
    Big a = Big(x)*one;
    Int b = Int(std::sqrt(double(a)));
    while (Big(b)*b < a) ++b;
    while (b && Big(b-1)*(b-1) >= a) --b;
    assert(b >= 0 && Big(b)*b >= a);
    return b;
}

// y, lo, hi and R below are integer multiples of 1/mesh.
Int transfer(Int N,Int k,Int y) {
    if (k*y < N*mesh) return std::min(one,sqrt_up(ratio(10*mesh,3*y)));
    Int a = (2*k+1)*y;
    return std::min(one,sqrt_up(ratio(k*(a+N*mesh),N*(a-N*mesh))));
}

Int gap(Int m, Int i) { return (m-i)*(2*m+2*i+3); }

struct Degree {
    Int m,N,q;
    std::vector<Int> c,A,Z,Y,err,p;
    Degree(Int m) : m(m),N(2*m+1),q(m-(m+75)/150),
                    c(m),A(m),Z(m),Y(m),err(m+1),p(m+1) {
        assert(1 <= q && q < m);
        Int M=N*(N+1)/2, secular=0;
        for (Int i=1; i<m; ++i) {
            Int j=m-i;
            c[i]=ratio((M+6)*(4*j+1),gap(m,i)*gap(m,j-1));
            A[i]=scale(c[i],(2*i+1)*(2*i+2),4*i+3);
            // Form each secular summand as a single rational.
            Big den=Big(gap(m,j))*gap(m,j-1)*gap(m,i);
            Big num=Big(M)*(4*j+1)*(M-gap(m,i));
            secular=plus(secular,store((one*num+den-1)/den));
        }
        assert(secular*10000 < 6515*one);
    }
    Int mixed(Int lo, Int hi) {
        const Int R=std::max(220*mesh,lo);
        Int E=scale(sqrt_up(ratio((2*lo+mesh)*mesh,(2*lo-mesh)*lo)),4,5);
        Int eta=scale(std::min(one,E),1051,1000);
        // First construct the entire table of weighted column differences.
        for (Int j=2; j<=m; ++j)
            err[j]=scale(transfer(N,2*j-1,lo),hi*(4*j-1),mesh*2*j*(2*j-1));
        Int sum=ratio(2*hi,N*mesh);
        for (Int j=m-1; j>=1; --j) {
            sum=plus(sum,err[j+1]);
            Int val=sqrt_up(ratio(N*(2*lo+mesh),2*j*(2*lo-mesh)));
            Int der=scale(transfer(N,2*j+1,lo),N*N*mesh,lo*gap(m,j));
            Z[j]=plus(val,der);
            Y[j]=std::min(Z[j],sum);
        }
        for (Int i=1; i<=q+1; ++i)
            p[i]=scale(sqrt_up(ratio(N*(2*R+mesh),2*i*(2*R-mesh))),mesh,R);
        // Treat the two ends of the summation-by-parts formula separately.
        Int part=plus(mul(A[1],mul(p[1],Y[m-1])),mul(A[q],mul(p[q+1],Y[m-q])));
        for (Int i=1; i<q; ++i) {
            Int j=m-i;
            Int change=scale(mul(A[i],Y[j]),m,i*j);
            part=plus(part,mul(p[i+1],plus(change,mul(A[i+1],err[j]))));
        }
        Int split=mul(eta,part),direct=0;
        for (Int j=1; j<m; ++j) {
            Int i=m-j,k=2*i+1;
            Int D=scale(sqrt_up(ratio((k+1)*N*mesh,R)),91*N*mesh,100*R);
            D=store(std::min(Big(D),Big(k)*(k+1)*one/2));
            Int y=scale(D,1051*hi,1000*mesh*N*N);
            Int x=mul(eta,transfer(N,k,R));
            Int yy=mul(y,Z[j]);
            Int sep=plus(mul(x,Y[j]),yy);
            Int sq=plus(plus(mul(x,x),mul(y,y)),scale(mul(x,y),1,10));
            Int together=mul(Z[j],sqrt_up(sq));
            Int term=mul(c[i],std::min(sep,together));
            direct=plus(direct,term);
            split=plus(split,i>q ? term : mul(c[i],yy));
        }
        return std::min(split,direct);
    }
};

void verify(Int start,Int end,Int threshold) {
    Int count=0,largest=0,worst=0,left=0,right=0;
    for (Int m=start; m<=end; ++m) {
        Degree degree(m);
        Int lo=mesh,last=mesh*(2*m+1);
        while(lo<last) {
            Int hi=std::min(last,lo+lo/3);
            Int value=degree.mixed(lo,hi);
            while (Big(value)*1000 >= threshold*one) {
                assert(hi-lo>1);
                hi=lo+(hi-lo)/2;
                value=degree.mixed(lo,hi);
            }
            ++count;
            if(value>largest) {
                largest=value; worst=m; left=lo; right=hi;
            }
            lo=hi;
        }
        assert(lo==last);
        if (m%512==0) std::fprintf(stderr,"checked through m = %lld\n",m);
    }
    std::printf("%lld..%lld  %lld intervals  max %lld/2^40  m=%lld  [%lld,%lld]/128\n",
        start,end,count,largest,worst,left,right);
}
int main() {
    verify(128,511,280);
    verify(512,4729,289);
}
