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

## Apply the comparison directly to the control system

In the notation of [the extended paper](https://arxiv.org/pdf/2005.12413v3#page=20), take $X=P\times\mathbb W$, where $P$ is plant space and $\mathbb W$ is the compact invariant domain. The input space $U$ is nonempty and compact. In each space write $d$ for its distance. Use the sum of squared component distances for $\Delta$ on $X$. Take $x=(p,w)$,

$$
f(x,u)=(f^p(p,u,w),s(w)),\qquad
\sigma(x)=d(p,\pi_x(w))^2,\qquad
\ell(x,u)=d(h(p,u,w),0)^2+d(u,\pi_u(w))^2 .
$$

For (4) use the distances induced by $Q$ on outputs and $R$ on inputs. Positive definiteness gives equivalent Euclidean metrics. In (12) one may replace $c_{o,1}$ by $c_{o,1}/\lambda_{\min}(R)$ and $c_{o,2}$ by $c_{o,2}/\lambda_{\min}(Q)$ to use those distances. The plant and exosystem metrics, measurement noise norm and raw observer error retain the paper's weights. The [weight comparisons and derivation from (35)](lean/GainBounds.lean) are formalized. In Lean [the model](lean/GainPlant.lean) works directly with the distances and the resulting comparison constants.

Write $L\gt 0$ for a common upper bound on the **squared** Lipschitz constants of $f^p$ in $w$, of $s$, of both regulator maps and of $h$ in $(p,w)$ at fixed $u$. Assumption 17 and (35) suffice since the latter gives $d(s(w),s(v))\le(c_{u,w}/c_{l,w})d(w,v)$. Only one step is required.

1. **Optimizer.** With no plant constraints, every sequence in $U$ is admissible. The [cost](lean/GainControl.lean) is the $j$-stage sum, defined recursively with zero empty cost. Plans are infinite sequences whose entries after stage $j-1$ are ignored. Every finite plan extends by any fixed control. Compactness of the product and continuity give attainment. Splitting off the first action or prepending a trial action to an optimal tail proves both Bellman identities. [Formal derivation](lean/GainBellman.lean)
2. **Uniform upper bound.** Test the controller at $\pi_u(w)$ and compare the plant to the regulator trajectory using (2), (3) with identity feedback. The stage loss is at most $L\sigma$, hence at most $(L/c_{s,l})V_s(p,\pi_x(w),w)$. This storage contracts by $\rho_s$ under the test. Thus $S=Lc_{s,u}/(c_{s,l}(1-\rho_s))$ works.
3. **Dissipation.** Write $d_o=c_{o,1}+c_{o,2}$ using the weighted-distance constants. In (12) choose the second state and control on the regulator, so the reference output is zero. Dividing by $d_o$ gives the required inequality for $W=V_o(p,\pi_x(w),w)/d_o$, with $B=c_{o,u}/d_o$ and $a=(1-\rho_o)c_{o,l}/d_o$. [Both storage proofs](lean/GainStorage.lean)
4. **Propagation and costs.** By (3) at a common signal and input, the squared plant distance grows by at most $c_{s,u}/c_{s,l}$. Changing the signal adds the Lipschitz contribution. The squared triangle inequality gives $D=2c_{s,u}/c_{s,l}+3L$ for the joint update. In the residual comparison use the triangle inequality through the other plant and its target to get $F=4+4L$. Applying $(r+s)^2\le(1+b)r^2+(1+b)s^2/b$ to each loss term gives $A_b=2L(1+b)/b$. [Formal inequalities](lean/GainGeometry.lean)
5. **Observer.** For the original solve at $\hat x_t\in X$ use $e_t=\Delta(x_t,\hat x_t)$, $v_t=\Vert\eta_t\Vert^2$. The comparisons and decay for $O_t$ are exactly (37a,b). The proof works for all such estimates, including the update (36). It does not need (37c).

This proves the source bound whenever the optimization starts in the stated prediction domain. Both constants are uniform. No controller changes occur in this assertion. [Explicit unprojected conclusion](lean/GainQuestion.lean)

## Estimates outside the domain

One can change only the input to the optimization. Retain the plant estimate and replace the signal estimate by any nearest point in the compact nonempty signal set. Keep the raw observer unchanged. Assume (37a,b) still hold for the actual closed loop. Distance from the true signal to the chosen point is at most twice the raw error, by the minimizing property and the triangle inequality. No convexity is needed.

Use $e_t$ equal to **four times** the raw squared error and replace $l$ by $l/4$. Then $e_t$ dominates the squared discrepancy at the solve, and $h$ is still an upper comparison constant. The accumulated estimate for the original error follows with initial coefficient $4C$ and unchanged $G$. Lean proves existence of the projection and the estimate for every choice of nearest point. The identity embedding gives the original unprojected case. [Projection theorem](lean/GainTracking.lean)

Unrestricted ambient prediction without projection has a different answer. See the [scalar counterexample](boundary.md).
