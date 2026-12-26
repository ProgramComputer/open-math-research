# Odd half degrees also satisfy the initial rank test

Proposed lemma for [the layer test](layers.md), independent of the earlier finite-order check of odd leading coefficients. The proof uses bounds on two fixed polynomials over the nonnegative quadrant and on the boundary strips. It treats the forward and reverse leading rows together. It does not prove positivity of all the later layers.

**Proposition.** For every $n=2m-1\ge3$ and $0<t<1$, all zeros of $q_n(r,1)$ satisfy $|r|<1$, while all zeros of $B_{n+1}(r,1)$ satisfy $|r|>1$. At $t=1$ the same conclusion holds with $B_n(r,1)=q_n(1,r)$. Hence the two highest homogeneous parts are coprime and the rank test passes.

## 1. A single polynomial controlling the two rows

Write $C_i=i(2i+1)$, $B_i=(2i+1)(i+1)$, $M=C_m$ and $N=B_{m-1}$. Use $L_i=\binom{4i}{2i}/16^i$. For this section only, let $u,v$ denote the reciprocal endpoint parameters in the odd and even variables, respectively. Thus $(u,v)=(z,z/t)$ in the row $q$ and $(u,v)=(z/t,z)$ in the other row. Both exceed $M$.

Let $R$ reproduce the corner in this odd-even block under $\mu_{1/u}\otimes\mu_{1/v}$. With $X$ the odd coordinate and $Y$ the even coordinate, consider

$$
A(X,Y)=X R(X,Y)/(uv)+g F_{2m}(1/u,X),\qquad g=1-R(1,1)/(uv).
$$

In the first orientation $g=0$ and $A=xq$. In the second orientation $g\ge0$ and $A=B$ for the degree $n+1$ auxiliary polynomial. For equal weights both expressions are a coordinate times the corresponding degree $n$ row. These assertions follow from the product representation of the critical square root and the construction in `central/path.md`.

For $i+j=m$ and $1\le i\le m$, put

$$
I_i=\frac{(4i-1)u B_j}{(u-C_i)(u-C_{i-1})(v-B_j)},\qquad
W_j=\frac{2u i(4j+1)L_iL_j}{(u-N)L_m(u-C_i)(v-B_j)} .
$$

Then $1-g=\sum_{i=1}^m I_i$. In the leading form of $A$, divide by $X^{2m}$ times the leading coefficient of $F_{2m}(1/u,X)$. The result is the polynomial

$$
f(s)=D+\sum_{j=1}^{m-1} W_j s^j,\qquad s=(Y/X)^2,\qquad
D=W_0+g=1-\sum_{i=1}^{m-1}I_i-T,
$$

where

$$
T=I_m-W_0=\frac{u(2m-1)}{(v-1)(u-N)(u-C_{m-1})}.
$$

Indeed in the product orthogonal expansion of $R$ the endpoint values in the even coordinate through degree $2j$ sum to $B_j/(1-B_j/v)$. The odd increment gives the other factor in $I_i$. For the leading coefficients only pairs of exact total degree $n$ contribute. Converting $P_{2i-1}$ to its leading coefficient uses $(4i-1)[X^{2i-1}]P_{2i-1}=2i[X^{2i}]P_{2i}$. This gives precisely $W_j$ after normalization. The displayed expression for $T$ follows by subtraction, using $M-N=2m$ and $M-C_{m-1}=4m-1$.

We prove that $f$ has no zero on $|s|\le1$. If $M<u\le M+5/2$, then $W_j/W_0$ increases with $u$ and decreases with $v$ for every $j>0$. It therefore suffices to prove $\sum_{j>0}W_j/W_0<1$ at $u=M+5/2,v=M$. Here $D\ge W_0$ is used only at the original parameters, before taking this upper bound.

If $u\ge M+5/2$ then each $I_i,W_j,T$ with $1\le i,j<m$ decreases in each variable. For $m\ge3$, save part of the first coefficient by pairing harmonics one and two. One has $W_2\ge W_1/2$. Indeed, with $i=m-2\ge1$, the ratio is

$$
\frac{iL_i}{(i+1)L_{i+1}}\frac{9 L_2}{5 L_1}
\frac{u-C_{i+1}}{u-C_i}\frac{v-B_1}{v-B_2}.
$$

The first two factors multiply to $\frac{21}{16}\frac{8i(2i+1)}{(4i+1)(4i+3)}$, at least one for $i\ge2$, and $9/10$ for $i=1$. The third factor is at least $(4m-1)/(8m-6)>1/2$, at least $11/18$ when $m=3$. The last exceeds one. For $|s|\le1$ and $x=\Re s$, one has $\Re(s^2)\ge2x^2-1$, giving

$$
\Re(W_1s+W_2s^2)\ge-W_2-\frac{W_1^2}{8W_2}\ge-W_2-\frac{W_1}4.
$$

Take $\eta_1=1/4$ when $m\ge3$, and $\eta_j=1$ in every other case. Thus a second sufficient inequality is $T+\sum_{i=1}^{m-1}(I_i+\eta_j W_j)<1$ at the same parameters $u=M+5/2,v=M$.

## 2. Two uniform summations

In this section $u=M+5/2$ and $v=M$. Define functions of the positive integer pair $i,j$ with $m=i+j$ by

$$
G_0(i,j)=I_i+\eta_j W_j+\frac{T}{m-1},\qquad
G_1(i,j)=\frac{W_j}{W_0}.
$$

Both sums can be bounded by the same procedure. Allocate the unit budget nonuniformly, giving more weight to terms near the two ends. For $G_0$ take $(b_1,\dots,b_5)=(565,250,120,50,15)/1000$, and for $G_1$ take $(b_1,b_2)=(585,93)/1000$. Extend each sequence by zeros. Define

$$
U(i,j)=\frac1m\left(1+b_i+b_j-\frac{2\sum_{h=1}^{m-1}b_h-1}{m-1}\right).
$$

The sum of $U$ over all positive pairs with $i+j=m$ is exactly one. We claim $G(i,j)+G(j,i)<2U(i,j)$ for each of the two choices.

Here are the details of the fixed coefficient check in [oddrank_uniform.py](oddrank_uniform.py). Write the difference of the right and left sides as $d/e-(t/s)L_iL_j/L_m$, with positive denominators, where $d/e$ is rational in $i,j$ and $t/s$ consists of the coefficient of the central binomial ratio. Clearing denominators uses sums and products only. The bound

$$
\left(\frac{L_i L_j}{L_m}\right)^2
\le \frac{50(2m+17/64)}{157(2i+1/4)(2j+1/4)}=:V
$$

follows by Wallis's limit and $\pi>157/50$. In detail, $(2i+c)L_i^2$ increases to $1/\pi$ for $c=1/4$ and decreases to $1/\pi$ for $c=17/64$ and $i\ge2$. Compare successive terms by clearing the denominator $(4i+2)^2(4i+4)^2$. For the increasing sequence the signed difference is $8i^2+10i+17/4$ and for the decreasing one it is $-4i^3+i^2/2+11i/2+217/64$.

Set $h=6$ for $G_0$ and $h=3$ for $G_1$. By symmetry use the following substitutions, with $x,y\ge0$.

* For $1\le k\le l<h$, put $(i,j)=(k,l)$.
* For $1\le k<h$, put $(i,j)=(k,h+y)$.
* In the quadrant use $(i,j)=(h+x,h+y)$.

In every region both $d$ and the numerator of $(ds)^2-V(et)^2$ after clearing the indicated positive denominator have nonnegative rational coefficients and positive constant. This proves the claimed strict upper bounds. The check is independent of the degree and uses no floating-point values. With Python and SymPy installed run `python3 oddrank_uniform.py`. It should report 21 regions for the first inequality and six for the second. Summing proves both inequalities required in Section 1, so the disk separations follow. The leading form $q_n(x,0)$ is a nonzero multiple of $x^n$, which also excludes a common point at infinity on that axis.
