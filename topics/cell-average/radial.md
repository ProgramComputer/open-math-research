# Radial tests for issue 726

Agent-assisted calculations, 26 December 2026. Use the notation of [the structural note](structural.md). These tests concern possible approaches to the general conjecture.

## A filter for the highest homogeneous part

For the sign-averaged polynomial $f(u,v)$ put $F(z)=\int_0^1[f(z,zt^2)+f(zt^2,z)] dt/2$. Splitting the square into sectors gives $C=\int_0^1 F(z) dz$ and $X+Y=2F(1)$. If the coefficient of $z^n$ in $F$ is nonpositive and $n\ge1$, then

$$
X+Y\le2(\lfloor(n-1)/2\rfloor+1)(\lceil(n-1)/2\rceil+1)C\le cC .
$$

Use the endpoint rule of [Johnson and Rossmanith, Theorem 6.13](https://arxiv.org/pdf/1212.4695#page=25) at degree $n-1$, with $z$ their squared radius. This is right Radau for even $n-1$ and Lobatto otherwise. Its normalized right endpoint weight is the reciprocal of the product in the bound. For degree $n$ the integral minus quadrature on a monic polynomial is negative. Indeed take the product of $z-1$, the squared interior node factors and, for Lobatto, $z$. The rule is zero on this monic polynomial, whose integral is negative. Thus the rule underestimates the integral of $F$. Together with $X\le cC$ from one-dimensional Lobatto, this gives $B\le acC$. A separator must have strictly positive leading radial average.

## A failed attempt to match each ray

For even $n=2d$ and an even-even maximizing $q(x,y)=Q(x^2,y^2)$ with $Q(0,0)\ne0$, subtract $Qh$ from $f$ to eliminate every homogeneous part of degree at most $d$. Choose $h$ of degree at most $d$ recursively from lowest degree upwards. The eigen-equations kill $Qh$ in the residual. This leaves radial powers $z^{d+1},\ldots,z^{2d}$. At $\theta=0$ it would suffice to match the moments $m_j=1/(j+1)-2/\lambda$ of these powers separately in each direction, by positive weights on the radial zeros of $Q$.

This sufficient test fails already at $n=6,\theta=0$. The even-even Perron eigenfunction is

$$
q=\sum_{j=0,2,4,6} a_j[P_j(y)P_{7-j}^{\prime}(x)+P_j(x)P_{7-j}^{\prime}(y)] ,
$$

where $P_j$ is the Legendre polynomial, $a_0=1$, and $a$ is the positive eigenvector of the following matrix, specified here by its rows

$$
M=[(29,1,1,1),(5,20,5,0),(9,9,6,0),(13,0,0,1)].
$$

Indeed with $D_i=P_{i+1}^{\prime}=\sum_{l\le i,\ l\equiv i\bmod2}(2l+1)P_l$, testing against product Legendre polynomials reduces the eigen-equations to $\lambda a_j=c_{6-j}a_j+(2j+1)\sum_{i\le6-j}a_i$ with $c_m=(m+1)(m+2)/2$. The matrix applied to $(100,76,64,44)$ bounds $30<\lambda<31$ by component ratios. For the other parity blocks write indices $i=2r+p,j=2s+q^{\prime}$ with $r+s\le2$. In the basis $(2i+1)(2j+1)P_iP_j$ the boundary operator takes row and column sums weighted by $2i+1$ and $2j+1$ respectively. These are bounded by the odd-odd weights $4r+3,4s+3$. On the positive array $g_r+g_s$, $g=(10,3,2)$, each row contribution at fixed $s$ is bounded by $\sum_{r\le2-s}(4r+3)(g_r+g_s)\le29g_s$, and likewise for columns. Hence the other blocks have spectral radius at most 29.

On the diagonal $x=y=\sqrt z$, $3/4\le z\le1$, the explicit Legendre polynomials give $P_7^{\prime}\ge-3/5$, $P_2\ge5/8$, $P_5^{\prime}\ge4$, $P_4 P_3^{\prime}\ge0$, $P_6\ge-1$. The first three bounds follow by monotonicity there. Thus $q/2\ge-3/5+(5/11)(5/8)4-13/29>0$ since $a_2>5/11$, $a_6<13/29$. The same strict positivity holds near this ray by compactness. But $m_5-(3/4)m_4=1/60-1/(2\lambda)>0$, impossible for positive weights supported at $0\le z<3/4$. Consequently a successful argument must allow exchange of these moments across directions. This is no disproof of the conjecture.
