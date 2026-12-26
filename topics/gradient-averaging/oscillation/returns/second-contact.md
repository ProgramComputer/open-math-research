# The first new gradient must be a contact unless flow returns

Partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 26 December 2026. ProgramComputer with OpenAI Codex. [Independent agent-assisted review](review.md) passed after the summation index correction below. No Lean or Rocq verification or priority claim.

## Statement

Use the unrestricted-dimensional objective-gap problem in [Anonymous, v0.1.0-candidate, §15, p. 19](https://doi.org/10.5281/zenodo.25459872). Let $f$ be convex and differentiable with $1$-Lipschitz gradient and $f(0)=\min f=0$. Fix $1\le h_i\le2$ and set $x_{i+1}=x_i-h_i g_i$ with $g_i=\nabla f(x_i)$. The initial norm is at most one. Write $U$ for the worst last-iterate value over all instances and dimensions. Assume $U>1/(2+4\sum_i h_i)$ and a trajectory attaining $U$ satisfies

$$
g_N\cdot(x_i-x_N)\ge0 \qquad (0\le i<N).
$$

Put $P=1/(2U)$, $y_i=x_i-g_i$, $u_i=f(x_i)-\Vert g_i\Vert ^2/2$ and $v_i=g_i\cdot y_i-u_i$. A contact means $v_i=0$. A run is a maximal block of consecutive equal gradients. A reverse arc goes from a later site to an earlier site, possibly within a run. A return to a run is a positive dual arc from a site strictly later than the run into any site on that run.

**Proposition.** For any reduced optimal dual, if no return enters either of the first two runs, then the second run is a contact. Equivalently, a positive intercept at the first change forces a return to at least one of these runs in every reduced optimal dual.

There is no rank assumption. All later intercepts may be positive or zero as permitted by interpolation. The proposition includes a norm-preserving first switch and permits later repetitions of earlier gradients. It rules out one source of noncontact trajectories. It leaves open later noncontacts, solutions with returns and the original all-schedule implication.

**Proof idea.** With no injection from the minimizer, the second run must receive all its flow from the initial run. Hence its gradient ties the initial score at the initial run's last lift. The two run derivatives then determine the mean exit gradient of the second run. One component must offset a large positive normal direction, another must offset the transverse motion. A two-by-two minor controls the mass in the critical case of two single-site runs. These requirements make the mean exit gradient too long to be a convex combination of later gradients.

## 1. Prerequisites and a two-run inequality

We use [endpoint variation](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/variation.md) and [terminal strictness](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/terminal.md). In a reduced dual there is no outflow from $N$ and no return to the minimizer. Injections $\psi_i$ from the minimizer sum to one, with $\psi_0,\psi_N>0$. Every finite site has a positive path to $N$, and every $u_i>0$. The dual quadratic

$$
Q=\frac{\Vert x_0\Vert ^2}{2P}-g_N\cdot x_N+\frac{\Vert g_N\Vert ^2}2
+\sum_{i,l\ \mathrm{finite}}\lambda_{il}(g_l-g_i)\cdot y_i
$$

is positive semidefinite for arbitrary trial data with the given updates. Its derivatives vanish at the maximizing trajectory. Set $p_i=\sum_l\lambda_{il}(g_l-g_i)$ and $w_i=g_N-\sum_{l\ge i}p_l$. Then $w_0=\sum_i\psi_i g_i=x_0/P$.

Write $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)$ for the interpolation residual. Before eliminating the values by flow balance, $Q$ is the upper bound minus the final value and minus the weighted sum of these residuals. The latter sum includes the injections, with terms $\psi_j v_j$.

Interpolation gives $v_i\ge0$. Equal gradients have equal intercepts, so we can write $v_G$ for the intercept of a sampled gradient $G$. At each lift $y_i$, the current gradient maximizes $G\cdot y_i-v_G$ over the sampled gradients. A positive outgoing arc requires equality of scores at its source. An injection requires a contact. In particular $v_{g_0}=v_{g_N}=0$.

Adding consecutive interpolation comparisons gives

$$
h_i(\Vert g_i\Vert ^2-\Vert g_{i+1}\Vert ^2)\ge(2-h_i)\Vert g_i-g_{i+1}\Vert ^2.
$$

Thus the norms do not increase. Rank at least two follows from endpoint variation, so the first gradient must change.

Assume for a contradiction that no return enters either of the first two runs but the second gradient $D$ has $v_D>0$. Write $A$ for the initial gradient and $0,\ldots,r$ for its run. The second run ends before $N$ by terminal contact. There are no injections into it. Thus all of its incoming flow from outside the run must come from the first run. Each run has positive exiting mass by the path property.

For any run $j,\ldots,l$ of gradient $G$ ending before $N$, define

$$
R=1+\sum_{j\le i<l}h_i,\quad t=h_l-1,\quad H=R+t.
$$

Write $m$ for its exiting mass, $E$ for the mean of its exit target gradients with flow weights and $\bar R$ for the corresponding weighted mean of $1+\sum_{j\le b<i}h_b$ at the exit sources $i$. Then $1\le\bar R\le R$. For the first two runs every exit goes to a later site. All exits to different labels must start at the last site of that run. Indeed if a later different $G'$ tied at an earlier site, subtracting a positive multiple of $G$ from this earlier lift would strictly favor $G'$ since $(G-G')\cdot G>0$. Exits to repeated labels may occur earlier.

Use unprimed parameters for the first run and primes for the second. Set $p=Pm$, $p'=Pm'$, $Y=y_r$, $X=x_{r+1}$ and $W=P w_{r+1}$. We will use

$$
\begin{aligned}
x_0-\bar R A&=(H/p)x_0+t(E-A),\\
X-\bar R' D-Y&=(H'/p')W+t'(E'-D),\\
W&=x_0-p(A-E),\\
0<p'\le p&\le2\bar R,\qquad
t^2p'\le 2\bar R'p(2\bar R-p).
\end{aligned}\tag{1}
$$

To verify the rows, identify the trial gradients within each run. Differentiate $Q$ in its common gradient at fixed start. A later copy outside the current run stays fixed during this variation, even when its actual gradient is the same. For the first run the exits give $-m(x_0-\bar R A)+Rm(A-E)$. Later lifts and the endpoint term give $H(w_0-m(A-E))$. The same calculation in the second run includes the additional incoming term $m'Y$ since every entering arc starts at $r$. The outgoing and incoming masses there agree. This proves the first three equations.

After minimizing in $x_0$, the Hessian on these two coordinates, multiplied by $P$, is

$$
\begin{pmatrix}
p(2\bar R-p) & t p'\\
t p' & 2\bar R' p'
\end{pmatrix}. \tag{2}
$$

The exit terms give fixed-start diagonals $2m\bar R$ and $2m'\bar R'$. Only the first run has an injection, of total mass $m$. This explains the correction $-p^2$ and leaves the mixed entry unchanged. For the mixed entry, varying $A$ changes $X-Y=-tA$ in the second row, whereas the post-first-run adjoint at fixed later gradients is independent of $A$ since no return enters the first run. Nonnegativity of the diagonal and determinant gives the last line of (1), along with the mass bound $m'\le m$.


## 2. The transverse components

Let $Y=L n$ with $L>0$ and $n$ a unit vector. Set $a=A\cdot n>0$. The entering arc to $D$ gives $D\cdot Y=aL+v_D$, so $d=D\cdot n>a$. Maximality of $\Vert A\Vert$ yields $A=a n+b e$ for a unit vector $e\perp n$ and $b>0$.

Write $B=R-\bar R$. The first row of (1) forces $t>0$. Indeed with $t=0$ it would give $B=HR/p$ by the transverse component, whereas the normal component would then require $L=HL/p$ and $B=R$, impossible. Since all exit scores agree at $Y$, including the repeated labels, $E\cdot n=d_E>a$ by the positive mass to $D$ and all $v_i\ge0$. The first row of (1) places $E$ in the span of $n,e$. Writing $E=d_E n-c e$ gives

$$
p>H,\qquad
\frac cb=\frac{HR/p-B-t}{t}>0. \tag{3}
$$

Indeed $L+B a=(H/p)(L+Ra)+t(d_E-a)$ implies $p>H$. For the second assertion,

$$
HR/p-B-t \ge HR/(2\bar R)+\bar R-H
\ge \sqrt{2HR}-H>0,
$$

since $H<p\le2R$. In particular the first adjoint has the form

$$
W=J n-Q_0 e,\qquad
J=L+Ra+p(d_E-a)>L+Ra,\qquad Q_0=(R^2-pB)b/t .
\tag{4}
$$

Write $D=d n-f e+z$ with $z\perp n,e$. At the last lift $Y'=Y-tA-R'D$ of the second run, $D$ supports over $A$, and the two scores tied at $Y$. Subtracting the comparisons and using $d>a$ gives

$$
(b+f)(tb-R'f)\ge(d-a)(ta+R'd)+R'\Vert z\Vert ^2>0 .
$$

Consequently $-b<f<tb/R'$. We claim $f\ge c$. Compare instead with the mean exit score from the first run, which also tied at $Y$. Use the same flow weights for the gradients and their intercepts. This gives

$$
(f-c)(tb-R'f)\ge(d-d_E)(ta+R'd)+R'\Vert z\Vert ^2. \tag{5}
$$

If $d\ge d_E$ the claim follows. Otherwise use $\Vert D\Vert \ge\Vert E\Vert$, because every first-run exit target is sampled at or after the first $D$. Put $K=(ta+R'd)/(d+d_E)$, so $0<K<R'$ by $d_E>a$ and $t\le1\le R'$. Substituting $d^2-d_E^2\ge -(f^2-c^2+\Vert z\Vert ^2)$ into (5) gives

$$
(f-c)\big(tb-R'f+K(f+c)\big)\ge(R'-K)\Vert z\Vert ^2.
$$

The bracket is positive since it equals $tb-(R'-K)f+Kc$ and $f<tb/R'$. Indeed $R'-K>0$, so the first two terms already sum to more than $Ktb/R'$. This proves $f\ge c$.

In particular $0<c<b$. From (3),

$$
R(R+t)<p(B+2t)\le2\bar R(R-\bar R+2t)\le(R+2t)^2/2.
$$

It follows that $R<(1+\sqrt5)t<4$.

## 3. The second run requires an exit gradient that is too long

Put $\eta=H'/p'$. By (1), $X=Y-tA$ and (4),

$$
t'E'=-(\eta J+ta+(\bar R'-t')d)n
+\big(\eta Q_0-tb+(\bar R'-t')f\big)e
-(\bar R'-t')z. \tag{6}
$$

The normal component already excludes $t'=0$. We claim

$$
\eta J+ta>t'\sqrt{aL/R'},\qquad
\eta Q_0-tb\ge t'tb/R'.\tag{7}
$$

For the first inequality, $\eta\ge(R'+t')/(2R)\ge t'/R$. Hence $\eta J>(t'/R)(L+Ra)\ge 2t'\sqrt{aL/R}$ and $R<4\le4R'$.

The second inequality is equivalent to

$$
p't^2\le R'(R^2-pB). \tag{8}
$$

If $R\ge2$, we have $R^2-pB\ge\bar R^2+B^2$. When $\bar R\ge2$ this is at least $2\bar R\ge p'$. When $\bar R<2$, every unit of mass to the second run leaves at $r$, with elapsed coefficient $R$. Every other coefficient is at least one. Therefore $\bar R\ge1+(R-1)p'/p$ and

$$
p'\le\frac{2\bar R(\bar R-1)}{R-1}\le\bar R^2.
$$

If $R<2$, then $R=1$ since all steps are at least one. Here $B=0$. For $R'\ge2$ we use $p't^2\le2$. Otherwise $R'=1$ as well. For $t^2\le1/2$ the same estimate gives $p't^2\le1$. For $t^2>1/2$, the minor in (1) gives $p't^2\le2p(2-p)<2(1-t^2)<1$ by $p>1+t$. This proves (8).

Since $\bar R'\ge t'$ and $d,f>0$, (6) and (7) now give

$$
\Vert E'\Vert ^2>\frac{aL}{R'}+\frac{t^2b^2}{(R')^2}.
$$

But by the tie at $Y$ and strict positivity of the last lifted value,

$$
0<D\cdot Y'-v_D=aL-ta d+tb f-R'\Vert D\Vert ^2.
$$

Since $f<tb/R'$, we have $\Vert D\Vert ^2<aL/R'+t^2 b^2/(R')^2$. This contradicts $\Vert E'\Vert \le\Vert D\Vert$ by nonincrease of gradient norms.

## Remaining issue

With returns, the second run can receive more flow than the first run sends to it. The second row gains an incoming sum of later lifts and its diagonal acquires a reverse-flow term. The estimate (8) does not follow from the same argument. The proof also uses that all earlier arcs entering the first noncontact come from a single run. Extending it to a later first noncontact would require controlling the incoming lifts from multiple earlier gradients.


## Exact regression checks

Use Python 3.10 or later with assertions enabled. No third-party package is needed. Run `python3 -B check_second.py` in this directory. Expect

~~~text
Two derivatives and three Hessian entries 112
Exit-mass inequalities by case [423, 414, 210, 75, 30]
Transverse bounds by normal ordering [152, 151]
~~~

The first test differentiates the original interpolation quadratic, with both types of early exits to later repeated labels. The raw trial inputs obey flow balance and need not be optimal. The other tests check the five cases of (8) and the two normal orderings in (5) on rational data. The universal conclusions rely on the proof above.
