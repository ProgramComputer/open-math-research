# A lower bound for all subgradient span methods under inexact smoothness

Proof by ProgramComputer with AI assistance from OpenAI Codex. 29 December 2026 UTC. The attribution for the original question and known endpoints is given below.

## Statement and proof outline

Consider [Conjecture 4.4 of Zoll and Grimmer, §4.3, p. 19](https://arxiv.org/pdf/2606.01505v2#page=19). Fix $\kappa,D>0$, $0\le q\le1$, a nonnegative integer $N$, a dimension $d\ge N+1$ and a starting point $x_0\in\mathbb R^d$. Set

$$
m=N+1,\qquad p=\frac{1-q}{1+q},\qquad
K_q=\frac{(1+q)^{-p}}{q^{q/(1+q)}},\qquad
B_m=K_q\frac{\kappa^{1/(1+q)}D^{2/(1+q)}}{m^{(2-q)/(1+q)}}.
$$

At $q=0$, use $0^0=1$, the continuous value for $q^q$.

**Theorem.** There exist a finite convex function $f$ on $\mathbb R^d$, a minimizer $x_{\ast}$ with $\lVert x_{\ast}-x_0\rVert =D$ and a fixed oracle $g(x)\in\partial f(x)$ with the following properties.

1. For all $x,y$, all $z\in\partial f(x)$ and all $\delta>0$,

$$
f(y)\le f(x)+\langle z,y-x\rangle+
\frac{\kappa}{2\delta^q}\lVert y-x\rVert ^2+\delta.
$$

The same inequality holds for $\delta=0$ when $q=0$. For $q>0$ the coefficient at $\delta=0$ is infinite and imposes no further condition.

2. Every sequence with $x_n-x_0\in\mathrm{span}\lbrace g(x_i):0\le i<n\rbrace$ for $1\le n\le N$ satisfies

$$
f(x_N)-f(x_{\ast})\ge
\frac{1-1/(2m)}{(1+1/\sqrt m)^2}\thinspace B_m.
$$

Writing $R_m$ for the factor, the additive error in the coefficient is $K_q(R_m-1)$. It tends to zero uniformly in $q$ because $K_q$ extends continuously to $[0,1]$. This gives the lower bound in the conjecture, which requires only $d\ge N+2$. The class here is defined by [Eq. (1.4)](https://arxiv.org/pdf/2606.01505v2#page=2). A lower bound for that class does not give the same conclusion for the smaller class with Hölder continuous gradients.

**Idea.** At the nonsmooth endpoint, the maximum of coordinate functions can force a method to discover just one new coordinate at a time, as in [Zoll and Grimmer, Theorem 4.2](https://arxiv.org/pdf/2606.01505v2#page=17). Smoothing a maximum can reveal many coordinates at once. To prevent this, space the intercepts apart by enough to pay for the smoothing. We use a different quadratic penalty for each coordinate. Its coefficient must be large enough for global inexact smoothness and small enough to fit within the gap between consecutive intercepts.

First we give the construction under two scalar inequalities on the coefficients. Then we meet both inequalities with a power law. The shift by $\sqrt m$ controls the discretization error without changing the leading constant.

## 1. The construction

Let $e_1,\ldots,e_m$ be the first $m$ coordinate vectors. For positive $a_i,b_i$ and nonnegative $t_i$, suppose

$$
b_i-b_{i+1}\ge t_i\quad (1\le i<m), \tag{1}
$$

$$
\frac{\delta^q a_i^2}{\kappa}\le t_i+\delta
\quad(1\le i\le m,\ \delta>0). \tag{2}
$$

Write $A u=\sum_{i=1}^m a_i u_i e_i$ and $S=\lbrace u\in\mathbb R^m:u_i\ge0,\ \sum_i u_i\le1\rbrace$. Define

$$
\Phi_x(u)=\langle A u,x-x_0\rangle+
\sum_{i=1}^m\left(b_i u_i-\tfrac12 t_i u_i^2\right),
\qquad f(x)=\max_{u\in S}\Phi_x(u).
$$

Compactness of $S$ and continuity give a finite maximum. The maximum of affine functions in $x$ is convex. Each maximizer $u$ at $x$ gives a subgradient $A u$, since $f(y)\ge\Phi_y(u)=f(x)+\langle A u,y-x\rangle$. The choice $u=0$ shows that $f\ge0$. At

$$
x_{\ast}=x_0-\sum_{i=1}^m (b_i/a_i)e_i
$$

all linear terms cancel, so $f(x_{\ast})=0$.

### Lemma 1. Global inexact smoothness

Condition (2) ensures the inexact smoothness inequality in the theorem.

**Proof.** If $u$ maximizes $\Phi_w$ on $S$, then any $v\in S$ satisfies

$$
\Phi_w(v)-\Phi_w(u)\le-\tfrac12\sum_i t_i(v_i-u_i)^2. \tag{3}
$$

Indeed the right derivative at zero of $\Phi_w(u+\lambda(v-u))$ for $0\le\lambda\le1$ is nonpositive. Expanding this quadratic at zero gives (3).

Fix $z\in\partial f(x)$ and put $h=y-x$. To control any such $z$ without an assumption about the maximizing face, take $\varepsilon>0$, $w=x-\varepsilon h$ and let $u,v$ maximize at $w,y$, respectively. The subgradient inequality and $f(x)\ge\Phi_x(u)$ give

$$
\langle z,h\rangle\ge \frac{f(x)-f(w)}{\varepsilon}
\ge\langle A u,h\rangle.
$$

Writing $r=v-u$, we obtain

$$
\begin{aligned}
f(y)-f(x)-\langle z,h\rangle
&\le \Phi_y(v)-\Phi_y(u)\\
&=\Phi_w(v)-\Phi_w(u)+(1+\varepsilon)\langle A r,h\rangle\\
&\le-\tfrac12\sum_i t_i r_i^2+
\frac{\delta^q}{2\kappa}\lVert A r\rVert ^2+
\frac{(1+\varepsilon)^2\kappa}{2\delta^q}\lVert h\rVert ^2\\
&\le \tfrac{\delta}{2}\sum_i r_i^2+
\frac{(1+\varepsilon)^2\kappa}{2\delta^q}\lVert h\rVert ^2.
\end{aligned}
$$

The first inequality uses $\Phi_y(u)=\Phi_x(u)+\langle Au,h\rangle$. The third uses (3) and completion of a square. The last uses (2) and orthonormality. Since $u,v\in S$, each has squared norm at most one and their inner product is nonnegative. Hence $\sum_i r_i^2\le2$. We may send $\varepsilon$ to zero in the resulting upper bound, which is independent of the selected maximizers. At $q=0$ we may then also send $\delta$ to zero. This proves the lemma.

### Lemma 2. One new coordinate per query

Under (1) there is a single oracle for which every sequence in the theorem has $x_n-x_0$ supported on the first $n$ coordinates. Consequently

$$
f(x_N)\ge b_m-\tfrac12t_m.
$$

**Proof.** For each $x$, let $k$ be the smallest index in $\lbrace 1,\ldots,m\rbrace$ such that $\langle e_j,x-x_0\rangle=0$ for every $k\le j\le m$. If there is no such index, set $k=m$. We claim that some maximizer at $x$ is supported on the first $k$ coordinates. This is automatic at $k=m$.

For $k<m$ move all mass $R=\sum_{j>k}u_j$ from indices $j>k$ to $k$. This preserves membership in $S$. The affected coordinates of $x-x_0$ are zero. As the $b_i$ are nonincreasing, the linear term gains at least $R(b_k-b_{k+1})$. Erasing the tail penalties can only help. The extra cost at $k$ is $t_k R(u_k+R/2)$, at most $t_k R$ because $u_k+R\le1$. By (1) the objective does not decrease. Applying this to a maximizer proves the claim.

For each $x$ choose one such maximizer $u(x)$ once and for all, and set $g(x)=A u(x)$. This choice also works when there are ties at $q=1$. If $x_i-x_0$ is supported on the first $i$ coordinates, $i<m$, then $k\le i+1$ at $x_i$ and $g(x_i)$ is supported on the first $i+1$. Starting with $x_0-x_0=0$, the span condition now gives the claimed support by induction. In particular the $m$-th coordinate of $x_N-x_0$ vanishes. Testing the simplex vertex $u_m=1$ in $\Phi_{x_N}$ proves the bound.

## 2. Fitting the penalties to the intercepts

We distribute the initial squared distance equally over the $m$ coordinates by imposing $a_i=b_i\sqrt m/D$. For $0<q<1$, maximizing $\delta^q a_i^2/\kappa-\delta$ shows that (2) needs a penalty proportional to $a_i^{2/(1-q)}$. A power law $b_i\propto i^{-p}$ gives gaps of order $i^{-1-p}$ in (1). Matching the powers gives $1+p=2p/(1-q)$, or $p=(1-q)/(1+q)$. The following exact choices implement this calculation without an asymptotic estimate of the gaps.

Set $s=\sqrt m$, $\alpha=1+1/s$ and let $C>0$ satisfy

$$
C^{1+q}=\frac{\kappa D^2}{m q^q ((1+q)\alpha)^{1-q}}.
$$

For $1\le i\le m$ take

$$
r_i=s+i,\qquad b_i=C r_i^{-p},\qquad a_i=\frac{\sqrt m}{D}b_i,\qquad
H_i=\frac{b_i}{(1+q)(r_i+1)},\qquad t_i=(1-q)H_i.
$$

Thus $t_i=p b_i/(r_i+1)$. The distance to the minimizer specified in Section 1 is exactly $D$.

### Lemma 3. The two scalar inequalities

These coefficients satisfy (1) and (2) for every $q\in[0,1]$.

**Proof.** For $i<m$ we have

$$
\frac{b_{i+1}}{b_i}=\left(1-\frac{1}{r_i+1}\right)^p
\le 1-\frac{p}{r_i+1}.
$$

This is the tangent bound at one for the concave power $u^p$ on the positive half-line, including its constant and linear endpoints. It proves (1).

For (2), the identity $p(1+q)=1-q$ gives

$$
\frac{q^q a_i^2}{\kappa H_i^{1-q}}
=\frac{q^q m}{\kappa D^2}\thinspace
b_i^{1+q}\big((1+q)(r_i+1)\big)^{1-q}
=\left(\frac{1+1/r_i}{\alpha}\right)^{1-q}\le1.
$$

Here $r_i\ge s$ and the definition of $C$ absorbs the largest possible ratio. If $0<q<1$, the weighted arithmetic–geometric mean inequality yields

$$
\frac{\delta^q a_i^2}{\kappa}\le
(\delta/q)^q H_i^{1-q}\le
\delta+(1-q)H_i=\delta+t_i.
$$

At $q=0$ the ratio bound gives $a_i^2/\kappa\le H_i=t_i$. At $q=1$ it gives $a_i^2/\kappa\le1$, and $t_i=0$. Both imply (2).

## 3. The leading constant

Since $r_m=m+\sqrt m=m\alpha$,

$$
\begin{aligned}
b_m
&=\left(\frac{\kappa D^2}{m q^q ((1+q)\alpha)^{1-q}}\right)^{1/(1+q)}
(m\alpha)^{-p}\\
&=B_m\thinspace \alpha^{-2p}.
\end{aligned}
$$

The exponent of $m$ is $-1/(1+q)-p=-(2-q)/(1+q)$. Each of $C$ and $r_m^{-p}$ contributes $\alpha^{-p}$. By Lemmas 1–3,

$$
f(x_N)-f(x_{\ast})\ge B_m\thinspace \alpha^{-2p}
\left(1-\frac{p}{2(r_m+1)}\right)
\ge B_m\thinspace \alpha^{-2}\left(1-\frac{1}{2m}\right),
$$

because $0\le p\le1$, $\alpha\ge1$ and $r_m+1\ge m$. This proves the theorem. The construction uses one function and one oracle at each fixed horizon, independently of the span method.

At $q=1$ the first lower bound is exactly $\sqrt\kappa D/\sqrt m$, the known bounded subgradient diameter case. At $q=0$ it has leading term $\kappa D^2/m^2$, also known. The interior result, combined with the upper bound stated in [Zoll and Grimmer, Theorem 4.3, pp. 18–19](https://arxiv.org/pdf/2606.01505v2#page=18), gives the leading minimax coefficient for the inexactly smooth class. The lower bound is independent of their upper-bound argument. No exact optimum for each finite horizon in the interior is implied.
