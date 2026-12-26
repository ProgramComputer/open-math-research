# The remaining horizontal degrees

Exact certificate for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). No Lean or Rocq verification. [Independent agent-assisted review](review/README.md) passed.

**Theorem.** Use the analytic bend (1) of [the horizontal proof](horizontal.md). For every even $n\ge4$, all $0<t\le1$ and all $|s|<1$, the three polynomials $q,B_e,W_e$ cannot vanish simultaneously at $(s,0)$.

The horizontal proof handles $n\ge512$. We prove the remaining cases by forcing the roots of two polynomials to lie in disjoint intervals, uniformly over a parameter interval. The statement concerns only the horizontal axis.

## 1. The sign criterion

Use Sections 1–2 of [the horizontal asymptotic argument](../even-axis/horizontal.md). Write

$$
Q(s)=\sum_{j=0}^m(-1)^j c_j D_{2j}(s),\qquad
T(s)=\mu_a\left(\frac{Q(x)-Q(s)}{x-s}\right)+\rho(1+a)s,
$$

where $D_{2j}=P_{2j+1}'$, $\mu_a=I-aE$, $m=n/2$, $c_m=1/l_m$ and, for $0\le j<m$, $i=m-j$,

$$
c_j=\frac{\delta(z-t)}{l_m(z-C_j)}
\left(\frac{l_i}{z-t C_i}+\frac{l_{i-1}}{z-t C_{i-1}}\right).
$$

For $j=0$ the first fraction inside the parentheses, with its prefactor, is evaluated as $\rho$. These are the coefficients of the axis polynomial in the cited argument. Its Lemma 3 and our choice of $e$ imply that a simultaneous zero requires $Q(s)=T(s)=0$. Only $0<s<1$ needs consideration, by parity and $Q(0)=\sum c_j l_j>0$.

It suffices to produce $n$ strictly increasing samples in $(0,1)$ at which the pairs of signs of $(Q,T)$ cycle through

$$
(+,-),\quad(-,-),\quad(-,+),\quad(+,+).
$$

Indeed $Q$ is even of degree $2m$ and these signs force $m$ positive roots, one in each interval between samples numbered $2i$ and $2i+1$, starting at zero. The odd polynomial $T$ has degree at most $2m-1$ and has both signs by the criterion. It has at most $m-1$ positive roots, all forced in the intervening intervals. Thus they have no common positive root.

## 2. Exact arithmetic

The [checker](finite.cpp) starts with $[0,1/2]$ and $[1/2,1]$. It bisects a parameter interval until the same $n$ samples give strict signs throughout. The endpoint $t=0$ is included by continuity. Floating point is used only to propose sample locations and brackets for $\delta$.

The type `Range` uses closed intervals with endpoints in units of $1/S$, $S=2^{43}$. All its operands are nonnegative. It takes lower and upper endpoint products for multiplication, and opposite endpoints for division, rounding outwards. Subtraction is used only with nonnegative result. The function `endpoint` verifies opposite strict signs in the decreasing secular equation at a proposed pair of brackets. The zero lower bound is also permitted, since $\delta>0$ for $t>0$. The value at zero is exactly zero. Monotonicity of $\delta$ then gives a valid enclosure over the entire parameter interval. The function `Weight` constructs enclosures for $c_j$, $aM c_j$, $\rho(1+a)$ and checks $0\le e<1$. The bound $\rho\le1$ is from the horizontal argument.

A sample has the form $s=x/2^{30}$, $x$ a positive integer. The checker requires $u=\sqrt{1-s^2}\ge1/(2n)$. Put

$$
H_k(s)=I_y\left(\frac{P_k(y)-P_k(s)}{y-s}\right).
$$

Both $P_k$ and $H_k$ obey the Legendre three-term recurrence for $k\ge1$. For $H_k$ this uses $I(P_k)=0$ for those $k$. Their initial pairs are $1,s$ and $0,1$. The function `Basis` computes them in units of $1/W$, $W=2^{58}$, with one truncation towards zero per step. The initial pairs are exact. For either solution $p_k$, the transition of the vector

$$
(u p_k,\ p_{k-1}-s p_k)
$$

multiplies the second coordinate by $k/(k+1)$ and then applies the orthogonal matrix with rows $(s,-u),(u,s)$. A truncation error $r$ in $p_{k+1}$ adds $(u,-s)r$, of norm at most $1/W$. Consequently the error in each $p_k$ for $k\le n$ is at most $n/(uW)\le2n^2/W$.

For each $j$ the three columns used for the sign tests, before the factors $(-1)^j,(-1)^j,(-1)^{j+1}$, are

$$
D_{2j}=\sum_{i=0}^j(4i+1)P_{2i},\qquad
\sum_{i=0}^j(4i+1)H_{2i},\qquad
\frac{s(C_j-D_{2j})}{M(1-s^2)}.
$$

The last expression follows from taking the endpoint mean of the divided difference of an even polynomial. At scale $V=2^{38}$ the first two columns cost at most

$$
b_0=\left\lceil 2VMn^2/W\right\rceil+2
$$

units of error, including conversion to the coarser scale. The third uses the converted first column. It costs at most $8b_0+2$ units because $s/(M(1-s^2))\le4n^2/M<8$. The function `eval` computes signed scalar products of these integer approximants and the coefficient intervals at scale $VS$, adding the preceding errors multiplied by upper coefficient bounds. The correction $\rho(1+a)s$ needs no rounding of $s$ since $2^{30}$ divides $V$. The checker accepts a sample only when the required signs hold strictly. The search strategy for the samples does not enter that implication.

## 3. Reproduction

Use a C++17 compiler with signed 128-bit integers and signed overflow instrumentation. Leave assertions enabled. For the symbolic cross-checks in the horizontal proof, use Python 3 with SymPy installed. From this directory run

```sh
clang++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -Wall -Wextra finite.cpp -o /tmp/check-horizontal
/tmp/check-horizontal
python3 -B constants.py
```

The C++ run on 26 December 2026 ended with

```text
PASS n=4,6,...,510 with 5047 intervals and 3087165 test points.
```

The count includes search samples, also in failed parent boxes. A different set of valid proposals would suffice. Every final interval has the required sign sequence. The symbolic script prints two monotonicity polynomials followed by `Wave and recurrence identities pass`.
