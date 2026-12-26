// Independent integer-interval verification of the m=9 grid in sampling.md.
// Use C++20, assertions enabled, and signed __int128 support.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <vector>
#ifdef NDEBUG
#error This verification requires assertions
#endif

using Int = std::int64_t;
using Wide = __int128;
constexpr int bits = 48;
constexpr Int one = Int(1) << bits;
constexpr Wide square = Wide(one)*one;

// Endpoints are multiples of 2^(-48). C++20 signed right shift rounds down.
struct Box {
    Int lo, hi;
    Box(int n = 0) : Box(Wide(n)*one, Wide(n)*one) {}
    Box(Wide l, Wide h) {
        assert(l <= h && l >= std::numeric_limits<Int>::min()
                      && h <= std::numeric_limits<Int>::max());
        lo = Int(l);
        hi = Int(h);
    }
    friend Box operator+(Box a, Box b) {
        return Box(Wide(a.lo)+b.lo, Wide(a.hi)+b.hi);
    }
    friend Box operator-(Box a, Box b) {
        return Box(Wide(a.lo)-b.hi, Wide(a.hi)-b.lo);
    }
    friend Box operator*(Box a, Box b) {
        Wide aa = Wide(a.lo)*b.lo, ab = Wide(a.lo)*b.hi;
        Wide ba = Wide(a.hi)*b.lo, bb = Wide(a.hi)*b.hi;
        Wide lower = std::min(std::min(aa, ab), std::min(ba, bb));
        Wide upper = std::max(std::max(aa, ab), std::max(ba, bb));
        return Box(lower >> bits, -((-upper) >> bits));
    }
    friend Box operator/(Box a, int n) {
        assert(n > 0);
        Wide l = a.lo, h = a.hi;
        return Box((l < 0 ? l-(n-1) : l)/n, (h > 0 ? h+(n-1) : h)/n);
    }
    Box inverse() const {
        assert(lo > 0);
        return Box(square/hi, (square+lo-1)/lo);
    }
};

// Enclose (1+cos(j*pi/n))/2 using the degree-20 Taylor polynomial.
// The degree-21 coefficient is zero. The residual fits in one endpoint unit.
Box angle(int j, int n) {
    if (j == 0) return 1;
    if (2*j > n) return 1-angle(n-j,n);
    constexpr Wide dec = 1000000000000000LL;
    Box pi(3141592653589793LL*Wide(one)/dec, 3141592653589794LL*Wide(one)/dec+1);
    Box t = pi*j/n;
    Box s = t*t, h = 1;
    for (int k = 10; k >= 1; --k) h = 1-h*s/(2*k*(2*k-1));
    return (1+h+Box(-1,1))/2;
}

constexpr int m = 9;
constexpr int nx = 225, ny = 135, nd = 180;
constexpr int C(int i) { return i*(2*i+1); }
constexpr int B(int i) { return (i+1)*(2*i+1); }
using Row = std::array<Box,m+1>;

// Z_0 = 0 at evaluation, s Z'_0 = 1. Advance the two standard Legendre
// solutions directly. Odd P and even Z are stored after division by X,
// so no inverse of the coordinate is needed, including at X=0.
struct Location {
    Box t;
    Row P, e, c, theta, extra;
    Location(Box t) : t(t) {
        Box s = 1-t;
        Row Z, derivative;
        Box oddP = 1, oddZ = -1;
        P[0] = derivative[0] = 1;
        for (int i = 1; i <= m; ++i) {
            e[i] = e[i-1]+(4*i-3)*P[i-1];  // P'_{2i-1}
            c[i] = c[i-1]+(4*i-1)*oddP;    // P'_{2i}/X
            P[i] = ((4*i-1)*t*oddP-(2*i-1)*P[i-1])/(2*i);
            Z[i] = ((4*i-1)*oddZ-(2*i-1)*Z[i-1])/(2*i);
            derivative[i] = 2*i*(oddZ-t*Z[i]); // s Z'_{2i}
            oddP = ((4*i+1)*P[i]-2*i*oddP)/(2*i+1);
            oddZ = ((4*i+1)*t*Z[i]-2*i*oddZ)/(2*i+1);
        }
        for (int i = 0; i <= m; ++i) {
            theta[i] = P[m]*derivative[i]-s*t*Z[m]*c[i];
            extra[i] = s*(P[m]*Z[i]-Z[m]*P[i]);
        }
    }
};

struct Params {
    Box z, invz, k, lead, gamma, delta;
    Row A, R, reciprocal, alpha, end;
    Params(Box d) : delta(d) {
        z = C(m)+d;
        invz = z.inverse();
        k = 2*m+d;
        lead = 2*m*k.inverse();
        gamma = d*invz*(1-invz);
        A[m] = 1;
        for (int i = 0; i <= m; ++i) {
            int j = m-i;
            if (i > 0 && i < m)
                A[i] = d*(z-1)*(4*j+1)*(z-C(i)).inverse()*(z-B(j)).inverse();
            reciprocal[i] = (z-B(i-1)).inverse();
            alpha[i] = k*reciprocal[i];
            end[i] = z*reciprocal[i];
        }
        for (int i = 0; i <= m; ++i) R[i] = 2*i*A[i]-2*(m-i)*A[m-i];
    }
};

struct Columns {
    Row W, D, H;
    Columns(const Location& r, const Params& p) {
        for (int i = 0; i <= m; ++i) {
            W[i] = r.P[i]+r.e[i]*p.reciprocal[i];
            D[i] = (r.theta[i]+(p.z-C(i))*r.extra[i])*p.reciprocal[i];
            H[i] = r.theta[i]-(p.z-C(i))*p.invz*r.P[m];
        }
    }
};

// Use the original q sums for both exchange differences. Evaluate K by
// its full triangular sum, without any prefix factorization.
Box evaluate(const Location& x, const Location& y, const Params& p, const Columns& X) {
    Columns Y(y,p);
    Row cy;
    Box difference, endpoint;
    for (int i = 1; i <= m; ++i) {
        int j = m-i;
        cy[i] = y.t*y.c[i];  // y c_i(y)
        difference = difference + p.A[i]*(x.t*x.c[i]*Y.W[j] - cy[i]*X.W[j]);
        endpoint = endpoint + p.A[i]*(C(i)*Y.W[j]-cy[i]*p.end[j]);
    }
    Box h = 2*m, a = p.lead;
    for (int i = 1; i < m; ++i) {
        int j = m-i;
        h = h + p.R[i]*p.alpha[i]*Y.W[j];
        a = a + p.R[i]*X.D[i]*Y.W[j];
    }
    Box b = h*Y.H[m], J, K;
    for (int i = 1; i < m; ++i) {
        int j = m-i;
        b = b + p.A[i]*Y.H[i]*(h*X.W[j]-p.alpha[j]*difference);
        J = J + p.A[i]*X.D[j]*(cy[i]*Y.D[m]-Y.H[i]*Y.W[m]);
        for (int l = i+1; l < m; ++l) {
            int r = m-l;
            K = K + p.R[i]*p.A[r]*(X.D[i]*X.W[l]-X.W[i]*X.D[l])
                                  *(cy[r]*Y.D[j]-Y.H[r]*Y.W[j]);
        }
    }
    Box E = 0-p.lead*p.delta*X.D[0]*y.P[m]*(1-Y.W[m]*p.k*p.invz)
              -p.gamma*x.P[m]*y.P[m]*endpoint;
    return (a*b+h*(E+2*m*J+K))/(2*m);
}

int main() {
    Int low = std::numeric_limits<Int>::max(), high = std::numeric_limits<Int>::min();
    int count = 0;
    std::vector<Params> parameters;
    for (int k = 0; k <= nd; ++k) parameters.emplace_back(3*angle(k,nd));
    for (int i = 0; i <= nx; ++i) {
        Location x(angle(i,nx));
        std::vector<Location> row;
        for (int j = 0; j <= ny; ++j) row.emplace_back(x.t*angle(j,ny));
        for (const auto& p : parameters) {
            Columns X(x,p);
            for (const auto& y : row) {
                Box g = evaluate(x,y,p,X);
                low = std::min(low,g.lo);
                high = std::max(high,g.hi);
                ++count;
            }
        }
    }
    // 37/16 +/- 97/50 = [149/400, 1701/400].
    assert(count == 5563216);
    assert(Wide(400)*low > Wide(149)*one && Wide(400)*high < Wide(1701)*one);
    std::printf("PASS %d nodes, bounds [%lld,%lld] / %lld\n",count,
                (long long)low,(long long)high,(long long)one);
}
