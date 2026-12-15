# Constant communication for scalar KT on a fixed network

## Statement

Let $N\ge1$ and let $W$ be a fixed nonnegative doubly stochastic matrix with $\rho(W-J)\lt1$, where $J_{ij}=1/N$ and the radius uses the complex spectrum. Choose a positive integer $q$ with

$$
M=W^q,\qquad |M_{ij}-1/N|\le\lambda/N,\qquad \lambda=1/1024.
$$

Such a choice exists since $WJ=JW=J^2=J$ and $W^q-J=(W-J)^q\to0$ by the spectral radius formula. No symmetry assumption is needed.

Write the unit-endowment potential and next prediction for $|s|\le n$ as

$$
F_n(s)=\frac{2^n\Gamma((n+1+s)/2)\Gamma((n+1-s)/2)}{\pi n!},
\qquad h_n(s)=\frac{sF_n(s)}{n+1}.
$$

Use round indices $t=0,1,\ldots$. With common endowment $e\gt0$, start at $S_0=0$, play $x_{i,t}=e h_t(S_{i,t})$, receive any $-c_{i,t}\in\partial\ell_{i,t}(x_{i,t})$ for a convex globally 1-Lipschitz scalar loss, and set $S_{t+1}=M(S_t+c_t)$. Put $a_t=N^{-1}\sum_i c_{i,t}$ and $A_t=\sum_{j\lt t}a_j$. For each $u\in\mathbb R$ we prove

$$
R_T(u)=\sum_{t\lt T}\frac1{N^2}\sum_{i,j}(\ell_{j,t}(x_{i,t})-\ell_{j,t}(u))
\le e+u A_T-e F_T(A_T).
$$

The supremum of $R_T(u)$ over all such streams is $o(T)$ for each fixed $e,u$. The budget depends on $W$ alone.

## Two estimates for prediction differences

The gamma recurrence gives $F_{n+1}(s\pm1)=F_n(s)\pm h_n(s)$. The function $F_n$ is even, positive and convex by log convexity of gamma. Define its next-step chord defect

$$
D_n(s,a)=F_n(s)+a h_n(s)-F_{n+1}(s+a),\qquad |a|\le1.
$$

As a function of $a$ it is concave, with both endpoints zero. Hence $D(a)\ge(1-|a|)D(0)\ge0$, suppressing $n,s$. If $|y|\le1$ and $|y-a|\le b(1-|a|)$ for some $b\ge0$, then

$$
|D(y)-D(a)|\le bD(a).
$$

Indeed, for $b\gt0$ put $d=(y-a)/b$. Both $a\pm d$ are admissible. Interpolate $y=(1-b)a+b(a+d)$ for $b\le1$ and $a=(y+b(a-d))/(1+b)$ for all $b\gt0$. Nonnegativity gives the remaining lower bound for $b\gt1$. The zero case is immediate.

**Transport.** For $|x|,|y|\le n$ and $|z|\le1$,

$$
|h_{n+1}(y+z)-h_{n+1}(x+z)|\le 2|h_n(y)-h_n(x)|.
$$

Take $y\ge x$. By convexity, $d(v)=F_{n+2}(y+v)-F_{n+2}(x+v)$ increases on $[-2,2]$ in the weak sense. The endpoint identities give $d(z+1)-d(z-1)$ equal to twice the prediction difference on the left. It lies between zero and $d(2)-d(-2)=4(h_n(y)-h_n(x))$.

**Local perturbation.** Under the conditions on $a,y,b$ above,

$$
|h_{n+1}(s+y)-h_{n+1}(s+a)|\le21 b D_n(s,a).
$$

Here is a discrete curvature estimate proving this bound. Write $t=n+1$, $A=F_n(s)$, $B=F_{n+1}(s)$, $H=h_n(s)$. For $x\gt0$ put $r(x)=\Gamma(x+1/2)^2/(x\Gamma(x)^2)$. Log convexity and the recurrence give

$$
0\lt r(x)\le1,\qquad r(x+1)-r(x)=\left(\frac1{4x}-\frac1{4(x+1)}\right)r(x).
$$

Sum to $x+m$ with integer $m\gt x$. Monotonicity gives $1\ge(1+1/(8x))r(x)$, so $r(x)\le1-1/(9t)$ for $x\le t$ and $t\ge1$. Direct substitution gives

$$
B^2=r((t+s)/2)r((t-s)/2)(A^2-H^2).
$$

Thus $H^2\le A^2-B^2$ and $A^2\le9t(A^2-B^2)$. Using $B\le A$ gives

$$
0\le h_{n+1}(s+1)-h_{n+1}(s-1)
=\frac{2(A^2+tH^2)}{(t+1)A}\le40(A-B).
$$

Now write $D_\pm(v)=D_{n+1}(s\pm1,v)$. The endpoint identities imply

$$
D_+(v)+D_-(v)=2D_n(s,v),
$$

$$
D_+(v)-D_-(v)=2H+v(h_{n+1}(s+1)-h_{n+1}(s-1))-2h_{n+1}(s+v).
$$

Subtract the second identity at $y,a$. The two defect changes cost at most $2bD_n(s,a)$ together. The slope term costs at most $40b(1-|a|)(A-B)\le40bD_n(s,a)$. Divide by two.

## Accounting for all previous rounds

Lipschitz continuity gives $|c_{i,t}|\le1$. Write $\bar v$ for a coordinate average. For any scalar $p$,

$$
|(Mv)_i-\bar v|\le\lambda N^{-1}\sum_j |v_j-p|.
$$

Choose the endpoint $p=\pm1$ nearest $a_t$ for $v=c_t$. Then use preservation of the mean and $p=a_t$ on subsequent steps. Thus $z=(M^{k+1}c_t)_i$ satisfies $|z|\le1$ and $|z-a_t|\le\lambda^{k+1}(1-|a_t|)$.

Set $E_0=0$ and $E_{t+1}=E_t/2+D_t(A_t,a_t)/6$. For every $k\ge0$,

$$
|h_t((M^kS_t)_i)-h_t(A_t)|\le\lambda^k E_t.
$$

At time zero this is immediate. For the next step use the decomposition

$$
(M^kS_{t+1})_i=(M^{k+1}S_t)_i+z.
$$

Apply transport with this common $z$, then the local estimate at $A_t$ with $b=2\lambda^{k+1}$. All arguments are admissible by averaging. The cost is at most $\lambda^k(2\lambda E_t+42\lambda D_t(A_t,a_t))\le\lambda^k E_{t+1}$.

Take $k=0$ and $y=e h_t(A_t)$. Each prediction is within $eE_t$ of $y$. Comparing first to $x_{j,t}$ by Lipschitz continuity and then to $u$ by the local subgradient inequality gives

$$
\ell_{j,t}(x_{i,t})-\ell_{j,t}(u)\le3eE_t+c_{j,t}(u-y).
$$

Average over pairs. Adding $6e(E_{t+1}-E_t)$ to this round's regret cancels the term $3eE_t$ and introduces $eD_t(A_t,a_t)$. By the definition of the defect, the resulting upper bound is $ua_t+eF_t(A_t)-eF_{t+1}(A_{t+1})$. Summing and using $F_0(0)=1$ and $E_T\ge0$ proves the finite bound.

## Uniform sublinearity

Evenness and convexity give $F_T(s)\ge F_T(0)\ge1/(T+1)$. The second inequality follows from the bases $1,2/\pi$ and $F_{n+2}(0)=(n+1)F_n(0)/(n+2)$. For $0\lt c\le1$, $cT\le s$ and $s+2\le T$ the recurrence gives $F_T(s+2)\ge(1+c)F_T(s)$. Thus when $2cT\le |s|\le T$, take $k=\lfloor cT/6\rfloor$ and step backwards $3k$ times. Bernoulli's inequality yields

$$
(T+1)F_T(s)\ge (1+c)^{3k}\ge(1+kc)^3\ge(c^2T/6)^3.
$$

For any $\delta\gt0$ choose $c=\delta/(4(1+|u|+\delta))$. In the outer range the last bound makes $e F_T(s)\ge |u|T$ for all sufficiently large $T$. In the inner range $u s\le\delta T/2$. In either case $e+u s-e F_T(s)\le\delta T$ eventually, uniformly in $s$. Apply this to $s=A_T$. Zero losses give a nonnegative supremum, as required.
