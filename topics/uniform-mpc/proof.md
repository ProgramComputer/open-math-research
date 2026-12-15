# Compare two horizons using a fixed number of controls

The issue in [Remark 12](https://arxiv.org/pdf/2005.12413v3#page=22) is that replaying an entire optimal input sequence can charge the same estimation error at every predicted stage. We copy a fixed number of controls and optimize the rest afresh. The price of copying may be large, but it depends only on the system. In particular, no incremental bound uniform over open-loop prediction times is needed.

## The abstract statement

Use one common state space $X$ and the same admissible input set $U$ at every state. Let $x^+=f(x,u)$, with nonnegative values $V_j$ satisfying the attained Bellman recursion

$$
V_{j+1}(x)=\min_{u\in U}\lbrace \ell(x,u)+V_j(f(x,u))\rbrace .
$$

Suppose a nonnegative residual $\sigma$ and a nonnegative storage $W$ satisfy, for every state, input and horizon,

$$
V_j\le S\sigma,\qquad W\le B\sigma,\qquad
W(f(x,u))-W(x)\le\ell(x,u)-a\sigma(x).
$$

Let $\Delta$ be nonnegative and symmetric, with $\Delta(x,z)\le2\Delta(x,y)+2\Delta(y,z)$. Assume

$$
\Delta(f(x,u),f(y,u))\le D\Delta(x,y),\qquad
\sigma(x)\le 2\sigma(y)+F\Delta(x,y).
$$

For each $b\gt 0$ suppose some $A_b$ works uniformly in

$$
\ell(x,u)\le (1+b)\ell(y,u)+A_b\Delta(x,y).
$$

All bounding constants above are positive. At time $t$ apply the first optimal input at $z_t$ with horizon $j_t$ to the true state $x_t$. Write $e_t\ge\Delta(x_t,z_t)$ for squared error or an upper bound and $v_t\ge0$ for noise energy. Assume an observer storage satisfies

$$
l e_t\le O_t\le h e_t,\qquad O_{t+1}\le\rho O_t+g v_t,\qquad 0\le\rho\lt 1,\quad l,h,g\gt 0.
$$

**Claim.** There are $j_{\ast},C,G\gt 0$ independent of the sequences such that for any $j_t\ge j_{\ast}$ and any $K\ge0$,

$$
\sum_{t=0}^K(\sigma(x_t)+e_t)
\le C(\sigma(x_0)+e_0)+G\sum_{t=0}^K v_t.
$$

[Formal statement](lean/GainStatement.lean) · [Final theorem](lean/GainSolution.lean)

## A short comparison

Set $H=S+B+a$, $q=1-a/H\in(0,1)$ and $Y_j=W+V_j$. At an optimal first move $u$ for $j\ge1$,

$$
0\le Y_{j-1}(f(x,u))\le Y_j(x)-a\sigma(x)\le qY_j(x).
$$

The middle inequality follows by Bellman equality and dissipation. The last follows from $Y_j\le H\sigma$. In particular $a\sigma\le Y_j$ for $j\ge1$.

For any nonnegative integer $m$ and any $i,j\ge m+1$, we have

$$
V_i(y)\le(1+b)V_j(x)+\frac{2S}{a}q^mY_j(x)+K_m\Delta(y,x),
\qquad K_0=SF,\quad K_{m+1}=A_b+DK_m.
$$

At $m=0$, bound $V_i(y)$ by $S\sigma(y)$, compare the residuals and use $a\sigma(x)\le Y_j(x)$. For the induction step, take an optimal first control at $x$ as a test control at $y$. Pay the stage comparison once. Apply the induction hypothesis to the successors with both horizons decreased by one. The displayed contraction supplies one factor $q$ and the one-step distance bound supplies $D$. Bellman equality restores $V_j(x)$. This is [`Gain.Model.copy`](lean/GainTail.lean).

## Changing the horizon and the estimate

Choose $b=a/(8S)$ and fix $m$ so that $(2S/a)q^mH\lt a/8$. Set $j_{\ast}=m+2$. At a given time write $j=j_t$, $i=j_{t+1}$, $z=z_t$, $y=z_{t+1}$, $x=x_t$ and $u=u_t$. The previous comparison applies from $f(z,u)$ with remaining horizon $j-1$ to $y$ with horizon $i$. Adding true-state dissipation and comparing the current stage costs gives

$$
W(f(x,u))+V_i(y)-W(x)-V_j(z)
\le -a\sigma(x)+b V_j(z)+A_b\Delta(x,z)
+(2S/a)q^mY_{j-1}(f(z,u))+K_m\Delta(y,f(z,u)).
$$

Both $bV_j(z)$ and the term containing $q^m$ are at most $(a/8)\sigma(z)$. Thus with $A=A_b+aF/4$ the right side is at most

$$
-(a/2)\sigma(x)+A\Delta(x,z)+K_m\Delta(y,f(z,u)).
$$

This is [`Gain.Model.drift`](lean/GainDrift.lean). Splitting the last distance at the true successor bounds it by $2e_{t+1}+2De_t$. The observer comparison bounds $e_{t+1}$ by $(\rho h e_t+g v_t)/l$. Consequently $Z_t=W(x_t)+V_{j_t}(z_t)$ satisfies

$$
Z_{t+1}-Z_t\le -(a/2)\sigma(x_t)+P e_t+L v_t,\qquad
P=A+2K_m(D+\rho h/l),\qquad L=2K_mg/l.
$$

## Sum once

Take $Q_{\ast}=(P+a/2)/((1-\rho)l)$. The increment of $Z_t+Q_{\ast}O_t$ is at most $-(a/2)(\sigma(x_t)+e_t)+(L+Q_{\ast}g)v_t$. The initial $Z_0$ is bounded by $(B+2S+SF)(\sigma(x_0)+e_0)$. Summation and nonnegativity give the stated estimate with

$$
C=2(B+2S+SF+Q_{\ast}h)/a,\qquad G=2(L+Q_{\ast}g)/a.
$$

See [`Gain.accumulate`](lean/GainSum.lean). The constants can be conservative. They establish uniformity, with no assertion that the best gain decreases with horizon.

## Instantiation on the paper's domain

Use $X=\mathbb R^{n_p}\times\mathbb W$ and $\Delta(x,y)=\Vert x-y\Vert ^2$. For the optimizer at $\hat x_t\in X$, use $e_t=\Vert x_t-\hat x_t\Vert ^2$, $v_t=\Vert \eta_t\Vert ^2$. The [domain and constants audit](source-review.md) derives the storage, value, stage and residual bounds and records the observer conditions. In its notation take $S=\gamma_s$, $B=\gamma_o$, $a=\epsilon_o$, $F=2c_\sigma$ and $A_b=1+(1+b)c_\ell/b$. Any zero upper constant can be enlarged. The compact input set, invariant state domain, continuity and absence of plant state constraints give the Bellman recursion with $V_0=0$. The comparison uses only a single step of (39).

Indeed, (3) at a common exosystem state gives a plant Lipschitz factor $\sqrt{\rho_s c_{s,u}/c_{s,l}}$ in the plant state under the same input. Add $L_w\Vert w-v\Vert$ for changing the exosystem argument of the plant, using Assumption 17. By (35), $s$ has Lipschitz factor $c_{u,w}/c_{l,w}$ on $\mathbb W$. Squaring yields a valid $D=2\rho_s c_{s,u}/c_{s,l}+2L_w^2+(c_{u,w}/c_{l,w})^2$. This argument even allows a larger invariant prediction domain with a merely Lipschitz exosystem if the other required bounds, including the regulator equations and admissibility, hold throughout it.

The deduction in this last section is on paper. The Lean proof begins at the abstract hypotheses. Equation (36) alone does not keep estimates in $X$. The [examples](source-review.md#test-of-arbitrary-ambient-continuation) explain why one must specify what happens at the boundary.
