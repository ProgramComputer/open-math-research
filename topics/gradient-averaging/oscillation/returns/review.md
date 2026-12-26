# Independent review of the second run and the rank-one condition

Agent-assisted, nonblind review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 26 December 2026. I did not develop the drafts. **Both conditional results pass mathematically, subject to correcting one summation index in the first draft.** The second draft uses a separate proof of deletion. I verified the required special case below so that the result can be read independently of that file. No Lean or Rocq coverage or priority assessment.

* The [second-run theorem](second-contact.md) forces the first gradient after the initial run to be a contact for steps in $[1,2]$, in any gradient rank. It assumes there is a reduced optimal dual with no positive arc from a site strictly after either of the first two runs into that run. It permits reverse arcs within runs and elsewhere.
* The [rank-one theorem](rank-limit.md) requires $h_i\ge1$ throughout, with no upper bound. It needs a reduced optimal dual with **no** positive arc $j\to i$ for $j>i$ and rank one after minimizing over the start. In this case all finite sites are contacts. If a noncontact occurs and there is a reduced optimal dual without reverse arcs, the gradient rank is at most $N-1$.

Neither theorem establishes that an optimal dual with the specified support exists. The second result does not imply that noncontact is impossible at lower gradient rank. The general averaging problem remains open.

## Source and conventions

I checked the saved text of [Anonymous, v0.1.0-candidate](https://doi.org/10.5281/zenodo.25459872), [§2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) and [Conjecture 1, §15, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The PDF matched the saved Zenodo checksum. With radius and smoothness normalized to one, its objective score is twice the worst gap. Halving both sides gives the benchmark $1/(2+4\sum h_i)$ in the drafts. The question is whether a single convex average, chosen before the instance and dimension, strictly improves the actual worst endpoint gap whenever that gap exceeds the benchmark. The drafts address a necessary condition on a hypothetical failure of this implication. They make no claim for a fixed dimension or the gradient norm.

I checked the [separation criterion](https://github.com/ProgramComputer/open-math-research/blob/83651d38fb49ef66b06815412a7175cb57becba5/topics/gradient-averaging/summary.md), [endpoint variation](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/variation.md), [terminal strictness](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/terminal.md) and the earlier run computations. An obstruction here means a maximizing trajectory strictly above the benchmark with $g_N\cdot(x_i-x_N)\ge0$ for every $i<N$. A reduced dual has no terminal outflow. Under the obstruction hypotheses no flow targets the minimizer. Its injections $\psi_i$ sum to one and $\psi_0,\psi_N>0$ in the step ranges used here. Every finite site has a path to $N$. Indeed the set of sites lacking a path has no exits, so balance gives no entries and connectedness forces it to be empty. We also have $u_i>u_N>0$ for $i<N$.

Writing $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)=u_i+v_j-g_j\cdot y_i$, the unshortened form is

$$
Q=\frac{\Vert x_0\Vert^2}{2P}-f_N-\sum_j\psi_j v_j-
\sum_{i,j\ \mathrm{finite}}\lambda_{ij} I_{ij}.
$$

Flow balance eliminates the lifted values and gives the displayed finite quadratic in the first draft. Positive arcs have zero residual on the maximizing data. Equal gradients have equal intercepts by the two ordered comparisons. At an earlier lift of a run with gradient $G$, suppose it tied a later target $G'\ne G$ with $\Vert G'\Vert\le\Vert G\Vert$. At the last lift $G'$ would strictly beat $G$ because $(G-G')\cdot G>0$. The step cap in the first result ensures this norm ordering even when a switch preserves the norm.

## Second run

**Index correction.** The draft at line 30 needs $w_i=g_N-\sum_{l\ge i}p_l$, where $p_l=\sum_j\lambda_{lj}(g_j-g_l)$. Using $p_i$ as summand would repeat one vector and break $w_0=x_0/P$. The later calculations use the corrected identity.

Suppose the second gradient $D$ has positive intercept. Terminal contact puts the end of this run before $N$. No injection reaches it. Balance and a path to $N$ give positive exit mass, all supplied from the last site of the first run. The ban on returns to the first run also rules out exits from the second run to the first.

For the two run variables keep all later gradients fixed, including later copies of these labels. For a run with starting point $x$, gradient $G$ and elapsed coefficients $R_i$, an exit $i\to j$ contributes $\lambda_{ij}[-(x-R_iG)+R_i(G-g_j)]$ to the derivative. Only the second term permits replacing $R_i$ by $R$ because at early exits $g_j=G$. The sum is $-m(x-\bar R G)+Rm(G-E)$. Later lifts and the endpoint give $H(w_{\mathrm{start}}+m(E-G))$. For the second run add $m'Y$. This reproduces (1), including the sign of $W=x_0+p(E-A)$.

The fixed-start diagonals are $2m\bar R$ and $2m'\bar R'$. An early exit to a repeated label still contributes to the diagonal because that later copy is held fixed. The mixed derivative is $tm'$ from $Y-X=tA$. The adjoint after the first run has no dependence on $A$ at fixed start because there are no returns to that run. Eliminating the start subtracts $P m^2$ only from the first diagonal. The scaled block is (2). Its determinant gives $t^2p'\le2\bar R'p(2\bar R-p)$, including the singular boundary.

The tie at $Y=Ln$ gives $d>a>0$ and thus $b>0$ by maximality of $\Vert A\Vert$. If $t=0$, the first derivative would make $x_0$ and $A$ collinear, impossible. The mean exit score must use the **mean of the target intercepts**. Every exit ties at $Y$, including all repeated labels. Positive mass to $D$ therefore gives $d_E>a$. The normal component forces $p>H$, the transverse component gives (3), and $Q_0=(R^2-pB)b/t$ follows from $W$. The lower bound $\sqrt{2HR}-H>0$ uses $H<p\le2R$.

At the last lift of the second run, subtracting the tie at $Y$ gives the two support inequalities. For the first, $(b+f)(tb-R'f)>0$ puts $-b<f<tb/R'$. For the second, $\Vert D\Vert\ge\Vert E\Vert$ holds even when the first gradient returns later, since every exit target occurs at or after the first $D$. The substitution with $K=(ta+R'd)/(d+d_E)$ works for both orderings of $d,d_E$. It gives

$$
(f-c)\big(tb-(R'-K)f+Kc\big)\ge(R'-K)\Vert z\Vert^2.
$$

Here $0<K<R'$ and the bracket exceeds $K(tb/R'+c)>0$. This proves $0<c\le f<tb/R'\le b$. The bound on $R$ reduces to $R^2-2Rt-4t^2<0$. Thus $R<(1+\sqrt5)t<4$.

I checked the two bounds in (7) separately. The normal projection uses $R<4R'$ and $\eta\ge t'/R$. For the transverse projection, $R^2-pB\ge\bar R^2+B^2$ follows from $p\le2\bar R$. When $R\ge2$ and $\bar R<2$, at least the fraction $p'/p$ of the first exits occurs with coefficient $R$, giving $p'\le2\bar R(\bar R-1)/(R-1)\le\bar R^2$. For $\bar R\ge2$ the bound follows from $p'\le2\bar R$. If $R<2$ it equals one. The only delicate subcase then has $R'=1$ and $t^2>1/2$, where the determinant gives $p't^2\le2p(2-p)<2(1-t^2)<1$. This checks (8). The normal component of (6) excludes $t'=0$ before any division by it. Finally

$$
\Vert E'\Vert^2> aL/R'+t^2b^2/(R')^2>\Vert D\Vert^2
$$

uses strict positivity of $u$ at the last visit to $D$ for the right inequality. Every second-run exit target is sampled later, giving the contradictory reverse bound. I found no need to assume a strict norm drop, planarity or contact at later sites.

## Rank and scalar trials

Let $M$ be the Hessian after eliminating the start, so the minimized quadratic on scalar gradients is $g^TMg/2$. The minimizing start is $P\psi^T g$. On the all-ones vector the quadratic is $(1+2\sum h_i-P)/2>0$. All coordinate rows of actual gradients lie in its nullspace by positive semidefiniteness. Thus gradient rank $N$ forces $M$ to have rank exactly one. The argument does not use the converse.

Collecting coefficients of the unshortened form gives the stated terminal row, row sums and first mixed entries. For $0<i<N$ the reverse terms in $M_{0i}$ are $-\lambda_{i0}-h_i\sum_{j>i}\lambda_{j0}$. For $i=N$ omit the last term entirely, as $h_N$ is undefined. For a noncontact $i$, $\psi_i=0$ makes $M_{iN}$ strictly positive. Both reverse-flow sign tests follow with the stated lower step bounds.

**A stronger warning about the scalar construction.** For a proper prefix with sum $s<0$ of the oriented vector $m$, take exactly $g=\mathbf1-(C/s)\mathbf1_{\mathrm{prefix}}$, with $C=\sum m_i>0$. Then $m^Tg=0$. We have $y_i-y_{i+1}=(h_i-1)g_i+g_{i+1}>0$ for $h_i\ge1$. The terminal derivative gives

$$
\psi_N y_N=\sum_{i<N}\lambda_{iN}(y_i-y_N)>0,
$$

since $\sum_{i<N}\lambda_{iN}=1-\psi_N\ge\psi_0>0$. The ordered data interpolate by taking the derivative piecewise linear through $(0,0)$ and $(x_i,g_i)$, extending it constantly on each exterior ray. All slopes lie in $[0,1]$. Yet **every** such interpolant has $v_0\ge v_N+(g_0-g_N)y_N>0$ from $I_{N0}\ge0$. Hence the positive initial injection necessarily leaves slack. This argument is conditional and supplies no obstruction.

The one-step example in the draft checks exactly. It illustrates the residual sign at the benchmark where $M=0$. Its homogeneous trial can be put at unit radius by replacing $f(x)$ by $f(2x)/4$ and dividing positions and gradients by two. I also tested a rank-one example with $h=1$, $P=26/9$, $\psi_0=\lambda_{01}=3/5$, $\psi_1=2/5$. Here $m=(-2/5,11/15)$ and the prefix trial has gradients $(11/6,1)$ and start $13/3$. The derivative

$$
\min(1,\max(0,x))+\min(5/6,\max(0,x-7/2))
$$

realizes the data with $f(0)=0$ and $x_0^2/(2P)-f_1=\psi_0v_0=5/4$. This certificate is deliberately suboptimal. The equal-weight dual gives $P=3$ and a smaller bound. The example tests the kernel argument alone.

## Equality and deletion

Suppose there is a noncontact and no reverse flow. With $a=\psi_0$ and $Y=y_0$ we have $\Vert Y\Vert^2+u_0=x_0\cdot Y\le P u_0$. At $Y$ compare the initial gradient, which has $v_0=0$, with each gradient receiving an injection anywhere in the trajectory. Thus $P>1$ since $u_0>0$ and $Y\ne0$. Dotting the first derivative with $Y$ gives $(Pa-h)\Vert Y\Vert^2\ge h u_0$ and consequently $a\ge h/(P-1)$. Then $Cm_0\le0$. For the noncontact $i$, $Cm_i>0$ by the row sum and $m_0m_i\ge0$ by the first mixed entry. Thus $m_0=0$. The zero diagonal forces $a=2/P$, so $P>2$ and $h=2-a$. The mixed row gives $\lambda_{0j}=a\mu_j$ where $\mu_j=\psi_j+\lambda_{0j}$ on the retained sites. In particular $\psi_j=(1-a)\mu_j$.

Here is a direct check of the deletion needed in the draft. Use $P'=P-2h=P(1-a)^2>0$. For arbitrary starting data $X,G$ the translated start is $Z=(1-a)(X-2G)$. The start terms satisfy

$$
\frac{\Vert X\Vert^2}{2P}-aG\cdot(X-G)=\frac{\Vert Z\Vert^2}{2P'}.
$$

Translating all suffix lifts by $-a(X-G)$ contributes $a\sum_j\mu_j g_j\cdot(X-G)$ to the suffix form apart from its start penalty. This matches the remaining terms on arcs from zero. Thus $Q=Q'$ identically with unchanged internal suffix arcs and injections $\mu$. For any fixed $G$, varying $X$ realizes every $Z$. This proves positivity and the principal submatrix assertion after minimization. As $m_0=0$, the retained matrix still has rank one.

For the actual data put $y_j'=y_j-aY$ and $u_j'=u_j-a u_0$. Internal slacks are unchanged and $v_j'=(1-a)v_j+aI_{0j}$. This is positive at the chosen noncontact and zero at every positive new injection. To check the inequalities **to** the minimizer, take the terminal derivative of $Q'=0$ at these data and dot it with $g_N$. Incoming tightness and $v_N'=0$ give

$$
\mu_N u_N'=\sum_{0<j<N}\lambda_{jN}(u_j'-u_N')\ge0 .
$$

The differences equal the original ones and $\mu_N>0$. This proves all remaining slacks are nonnegative. Interpolation gives a genuine suffix trajectory. Its start is nonzero since $g_N\ne0$. Scaling to unit radius preserves the suffix signs and the strict intercept sign, and gives equality at $1/(2P')$ by complementarity. The inequality $P'<1+2\sum_{i>0}h_i$ is strict. Thus deletion preserves all hypotheses, including absence of reverse arcs. Repeating until the original noncontact reaches the initial position contradicts initial contact. The proof never needs the upper step cap here.

## Readability and packaging

1. Correct the summation index above. Give the definition of $I_{ij}$ and say explicitly that the sum in the unshortened form includes injections. Define a reverse arc between individual sites separately from a return to a run.
2. In the first proof, distinguish fixed later copies of a gradient from the trial variable common to the current run. Explain that the mean score averages the intercepts too. One sentence about the positive bracket after (5) suffices for both orderings of the normal components.
3. Specify the prefix perturbation coefficient and describe the homogeneous scaling of the example. The direct strict-slack argument above makes the failure of the proposed test transparent.
4. The original deletion link points to a sibling scratch folder. Include its proof or the short equality case above when packaging. In the latter case spell out the terminal derivative, because $u_N'\ge0$ is essential for interpolation. State the intercept formula before normalization.

## Exact checks

I ran both commands with Python 3.13.5 and assertions enabled. They require only the standard library. In the reviewed directory run

~~~sh
python3 -B check_second.py
python3 -B review/check.py
~~~

The supplied checks returned 112 derivative cases, mass counts $[423,414,210,75,30]$ and transverse counts $[152,151]$. My [independent tests](review/check.py) returned

~~~text
Hessian row checks 608
Run derivatives and principal blocks 576
Exact first-site deletions 132
Kernel examples including unit radius 3
~~~

I formed the full Hessian directly from the original ordered interpolation multipliers and eliminated the start by a Schur complement. Tests include balanced flows with reverse arcs, early exits to repeated labels, internal cycles, end steps one and two, and steps above two for the rank identities. The deletion tests compare the entire matrices under the change of variables. The finite checks test algebra. They do not presume those trial flows are optimal or replace the universal arguments.

The SHA-256 digests identify the drafts before corrections.

| File | SHA-256 |
| --- | --- |
| `second-contact.md` | `0b1f17941c6f115ebeb830ef1f4e92a9ae3824801648e62869a6199108c6dc3c` |
| `rank-limit.md` | `acb8f8c103deb10d2d451b7889b86398a7bc29c89e9fa4c4d9c7dededbc64b71` |
| `check_second.py` | `f35a759f13c6b64288d1a2c85ea6a7b2c4fe732205fc6554e6bc272c278161e8` |
| `reverse.md` | `bee893b89dd9dcf331d07e47b6bf81372ee4bb7d089e7bf0ad2bb2e04df876db` |
