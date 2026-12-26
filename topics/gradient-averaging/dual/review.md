# Independent review of the endpoint and affine dual arguments

Agent-assisted mathematical review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. The reviewer saw the drafts and took no part in developing them. This was an independent, nonblind review of partial results. No Lean or Rocq verification or priority claim.

**Verdict.** The adjoint, support and contact arguments in [the variation draft](variation.md), the stronger [terminal and intermediate-source results](terminal.md), [the alternative terminal proof](second-terminal.md), and both theorems in [the output draft](affine-output.md) pass. Below I give independent derivations and clarify a kernel argument where a stronger inference would be false. The conditions on an obstruction do not exclude one in general. In particular, optimality among convex combinations does not imply optimality among affine combinations by any argument here.

## Target and conventions

I checked the local source extracts for [Luner and Grimmer, arXiv v4, §3.2.1, printed p. 12](https://arxiv.org/pdf/2402.12493v4#page=12) and the anonymous candidate release of 20 December 2026, [§2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) and [§15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The objective-gap question compares a fixed average with the **actual worst endpoint** over all finite dimensions. This agrees with the prose before Conjecture 3.3. The displayed comparison there is with the benchmark itself. The anonymous release doubles both normalized quantities. I did not audit the external one- and two-step proofs.

Translate and scale to a convex function on Euclidean space with gradient Lipschitz constant at most one, minimum zero at zero and $\Vert x_0\Vert\le1$. Fix $N\ge1$, $h_i>0$, $g_i=\nabla f(x_i)$ and $x_{i+1}=x_i-h_i g_i$. Write $U$ for the worst $f_N$, $k=g_N$, $s_i=\sum_{j<i} h_j$, $D_i=1+s_i$ and $B=1/(2+4s_N)$. An obstruction means $U>B$ and **one** maximizer has $a_i'=k\cdot(x_i-x_N)\ge0$ for all $i<N$. Set $a_N'=0$. By [the separation lemma](../summary.md), such an obstruction exists exactly when the requested strict improvement fails above $B$. In this equivalence convexity of the unrestricted Gram face is essential. Its image under the $a_i'$ is compact and convex, so disjointness from the orthant gives one uniformly negative weighted derivative on this face. Compactness extends the sign nearby, and smoothness controls the quadratic error for a small fixed move.

Use $y_i=x_i-g_i$, $u_i=f_i-\Vert g_i\Vert^2/2$, zero data at $\star$, and

$$
I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j),\qquad v_i=I_{\star i}=g_i\cdot y_i-u_i .
$$

All ordered slacks are nonnegative by smooth interpolation. Conversely, the quadratic envelope of the maximum of the affine supports through the lifted sites realizes the data. The supporting inequalities imply that $y_i$ minimizes the envelope expression at $x_i$, with gradient $g_i$. This also checks the direction of each ordered arc. The Huber lower example gives $U>0$, so all maximizers have unit initial norm by dilation. No sampled gradient can vanish on a maximizer, since all later iterates would then stay at a minimum.

## 1. Flow signs and stationarity

For an arc $i\to j$ give weight $\lambda_{ij}\ge0$ to $I_{ij}$. The required net **inflow** is one at $N$, minus one at $\star$ and zero elsewhere. In particular $\sum\lambda_{ij}(u_i-u_j)=-u_N$. The exact slack decomposition is

$$
U-f_N=U(1-\Vert x_0\Vert^2)+Q+\sum_{i,j}\lambda_{ij}I_{ij},
\qquad
Q=U\Vert x_0\Vert^2-\Vert k\Vert^2/2+
\sum_{i,j}\lambda_{ij}g_j\cdot(y_i-y_j).
$$

An optimal flow with $Q$ positive semidefinite exists by the ordinary SDP dual. The proposed strict point works after omitting self-pairs. A diagonal quadratic of Hessian $A$ with distinct eigenvalues in $(0,\min(1,1/\max_i h_i))$ and a small start with positive entries gives slack $(x_i-x_j)^{\mathsf T}A(I-A)(x_i-x_j)/2>0$. Distinct polynomial degrees give full rank with $N+2$ eigenvalues. The history analogue uses $N+1$. Compactness follows from the norm recursion and smoothness at the minimizer. Thus complementary slackness applies to **every pairing** of a maximizing trajectory and an optimal flow.

Put $p_i=\sum_j\lambda_{ij}(g_j-g_i)$ and $q_i=\sum_j\lambda_{ji}(y_i-y_j)$. The identity

$$
(g_j-g_i)\cdot(y_i-y_l)=I_{lj}-I_{li}-I_{ij}
$$

gives $p_i\cdot q_i\ge0$ on such a pairing. Before substituting the recursion, the finite $y_i$ and $g_i$ derivatives of $Q$ are $p_i-\mathbf1_{i=N}k$ and $-q_i-\mathbf1_{i=N}k$. Substitution gives the actual derivatives

$$
\partial_{x_0}Q=2Ux_0-\sum_j\lambda_{\star j} g_j,\quad
\partial_k Q=-p_N-q_N,\quad
\partial_{g_i}Q=h_i\left(k-\sum_{j>i}p_j\right)-p_i-q_i\quad(i<N).
$$

They vanish on the kernel. On a maximizing trajectory the sign of the dot product now forces $p_N=q_N=0$. With $w_i=k-\sum_{j\ge i}p_j$ this yields $w_N=k$, $w_0=2Ux_0$, $w_i=w_{i+1}-p_i$ and $h_i w_{i+1}=p_i+q_i$. Summing $q_i$ over finite sites gives $y_N+\sum_i\lambda_{i\star}y_i$, hence the claimed identity for $x_N$. Also $q_i\cdot g_i=\sum_j\lambda_{ji}(u_i-u_j)$ on the active arcs. Multiplying by $g_i$, adding $u_i p_i$ and summing gives $u_N k$ by balance.

**Clarification for scalar tests.** An arbitrary vector in the kernel need only satisfy $p_N+q_N=0$. For $N=h_0=1$, $U=1/6$, take unit weights on $\star\to N$, $0\to N$ and $N\to0$. Then $Q=(x_0-3k)^2/6$, yet $(x_0,g_0,k)=(0,1,0)$ gives $p_N=1$, $q_N=-1$. The connectivity test separately has $p_N=0$, the unreduced diagonal test uses only the sum, and after removing terminal outflow $p_N=0$ identically. I found no misuse in the drafts. Retain this distinction when shortening them.

**Removing terminal outflow.** Write $t=\sum_i\lambda_{iN}$, $b_i=\lambda_{iN}/t$ and $\bar y=\sum b_i y_i$. Rerouting $b_i\lambda_{Nj}$ from each predecessor to each successor, deleting outflow from $N$ and retaining inflows $b_i$ preserves balances even if some self-arcs are dropped. Direct subtraction gives $Q_{\mathrm{new}}-Q=-p_N\cdot q_N/t$. One cannot assume that this correction is positive on arbitrary data. For fixed history the new form is minimized at $k=x_N-\bar y$, where the old $q_N$ is zero. The old nonnegative value at this point proves the new form positive semidefinite. Call this choice reduced.

## 2. Support and terminal contacts

**Connectivity.** The minimizer and terminal site share a weak component by balance. On a separate component $C_0$, test $x_0=0$ and $g_i=\mathbf1_{i\in C_0}$. Internal balance gives $Q=0$ and all $p_i=0$. The derivatives give $q_i=0$ on finite sites. But $y_i\le0$ and $y_N=-\sum_{i\in C_0}h_i<0$, contradicting the sum of the $q_i$.

**Increasing projection.** If all finite $p_i=0$ on a maximizer, $q_i=h_i k$ for $i<N$. Each positive outgoing arc there has $(g_j-g_i)\cdot k\ge0$ by the two-arc identity, hence equality by averaging. Each such site has a path to $N$ or $\star$, since a set without either path has zero outflow across its boundary and therefore zero inflow. The vector equation $p_i=0$ is harmonic with boundary $0,k$. Applying the maximum principle to the projections gives $g_i\in[0,k]$. No $g_i$ vanishes, so equality of projections along the paths gives $g_i=k$ everywhere. Then $U\le k\cdot x_0-(s_N+1/2)\Vert k\Vert^2\le B$. Above $B$, the last nonzero $p_r$ therefore satisfies $p_r\cdot k\ge\Vert p_r\Vert^2/h_r>0$. This establishes the existence of a tight arc increasing the projected gradient, without an ordering of the other arcs.

**Strict positivity.** On an obstruction, interpolation gives

$$
u_i\ge U+\Vert k\Vert^2/2+a_i'-k\cdot g_i.
$$

If $u_i=0$ before the endpoint, then $k\cdot g_i>0$ and $a_i'\ge h_i k\cdot g_i$ imply $h_i<1$. Unit descent makes $y_i$ a minimizer. The Lipschitz gradient attains its full allowed change along $[y_i,x_i]$, so its values on that segment are the linear interpolation of the endpoint gradients. Integrating gives $u_{i+1}=0$ and $g_{i+1}=(1-h_i)g_i$. From the first zero onward we have a tail of positive multiples of $k$, possibly only $N$.

On that tail $q_i\cdot g_i=-\sum_j\lambda_{ji}u_j\le0$. Starting with $q_N=0$ and $w_N=k$, the inequality $h_i q_i\cdot w_{i+1}\ge\Vert q_i\Vert^2$ forces $q_i=0$ and $w_i=(1-h_i)w_{i+1}$ successively. Thus no positive arc enters the tail from the preceding finite sites, and those sites have no arcs to $\star$ by strict positivity there. Balance and connectivity force the tail to begin at zero. Collinearity is impossible on an obstruction. Indeed $x_0$ is in the gradient span by stationarity, and collinearity through zero with the suffix signs gives $k\cdot g_i\ge\Vert k\Vert^2$ by monotonicity. Completing the square again gives $U\le B$. This proves $u_i>0$ throughout the obstructing trajectory and rules out every return to $\star$ in every optimal flow.

**Affine hull.** If any maximizer allowed a linear functional equal to one on every sampled gradient, including $k$, applying it componentwise would give a scalar kernel vector $(X,1,\ldots,1)$. As no return arcs remain, $Q=U X^2-X+s_N+1/2$. This is strictly positive for $U>B$. Thus all maximizers have zero in their gradient affine hull. The rank conclusion for the obstruction itself uses its suffix signs.

**Strict minimum at the endpoint.** For $h_i\ge1$, $y_i$ lies on the iterate segment, giving $u_i\ge u_N+\Vert k\Vert^2$. For $0<h_i<1$ put $e=y_i-y_{i+1}$. Adding the two interpolation inequalities gives $h_i g_i\cdot e\ge\Vert e\Vert^2$. Consequently

$$
u_i-u_{i+1}\ge ((1-h_i)g_i+e)\cdot e\ge\Vert e\Vert^2/h_i.
$$

An earlier equality with $u_N$ therefore forces a terminal interval of equal $y_i=y_N$ and $g_i=c_i k$ with $c_i>1$ before $N$. Then $v_i=c_i v_N+(c_i-1)u_N>0$ at those earlier sites. Take a reduced dual. The nonterminal part of that interval receives nothing from $\star$ or $N$. As in the zero-tail argument, $q_i\cdot g_i\le0$ forces $q_i=0$ throughout, excluding any inflow from larger $u_j$. Balance and connectivity contradict a nonempty such part. Finally $q_N\cdot k=0$ gives $\sum_j\lambda_{jN}(u_j-u_N)=0$ for **any** optimal dual. Strictness at every earlier site and total inflow at least one force $\lambda_{\star N}>0$. Complementarity gives $v_N=0$ on the whole maximizing face. This proves the stronger result even for short steps.

## 3. Earlier sources

In a reduced optimal flow let $\psi_i=\lambda_{\star i}$. If $h_r\ge1$ and there is no inflow to $r$ from $\star$ or any earlier site, the scalar test $x_0=0$, $g_i=\mathbf1_{i=r}$ gives $Q=(1-h_r)\sum_{i>r}\lambda_{ir}$. Connectivity and balance force $h_r=1$. Now $y_i$ equals $-1$ from $r$ onwards and zero earlier. The kernel condition fails because $p_N=0$ while $q_N=-\psi_N-\sum_{i<r}\lambda_{iN}<0$. In particular $\psi_0>0$ whenever $h_0\ge1$.

For $N\ge2$ put $a_0=h_0\ge1$. Suppose only $\psi_0,\psi_N$ are positive among the source weights. For $1\le a_0\le3/2$, $U\le f_1\le1/(2+4a_0)$ by the empty-prefix case of [the one-step bound](../prefix-affine.md). Equality forces $g_1=k$ and $a_1'=0$ by interpolation, so $a_2'=-h_1\Vert k\Vert^2<0$, impossible even when $2=N$. But at $g_0=k=1$, intermediate gradients zero and $x_0=1/(2U)$ the form is

$$
a_0+1/2-1/(4U)-(a_0-1)\sum_{0<i<N}(\lambda_{i0}+\lambda_{iN})<0.
$$

For $a_0>3/2$ the point at step $3/2$ lies on the first segment, so $U\le1/8$. Minimizing over the start for each of the two isolated endpoint gradients gives $\psi_0\le4U$ and $\psi_N\le\sqrt{2U}$. Since they sum to one both equal $1/2$ and $U=1/8$. Tightness of the first test forces every finite $\lambda_{i0}=0$. On its kernel vector $x_0=2$, $g_0=1$, other gradients zero, all $p_i=0$ for $i>0$. Thus $q_i=(1-a_0)\lambda_{0i}=0$ at all intermediate sites. They receive nothing from outside, contradicting balance and connectivity. This proves the intermediate-source claim without restricting later steps.

## 4. Output characterization

Here a history stops at the queries $0,\ldots,N-1$ and the minimizer. For an output $z=x_0-\sum_{i<N}H_i g_i$, the ratios $H_i/h_i$ are the successive suffix sums of the output weights. This is a bijection between affine weights and formal coefficient vectors $H$, including for a particular history whose gradients are dependent. The simplex condition is precisely that these suffix sums decrease weakly from at most one to at least zero.

By [the history argument](../history.md), an upper bound $U>0$ is equivalent to a probability vector with $b_\star=a$ and history flows of finite net inflow $b_i$ such that

$$
Q_H=U x_0^2+\sum_{i,j}\lambda_{ij}g_j(y_i-y_j)
-\tfrac12\left(z-\sum_{i<N}b_i y_i\right)^2\ge0
$$

on arbitrary scalar data. For clarity, the largest gap at fixed history is the minimum over $b$ of $\sum b_i u_i$ plus this half squared distance. The upper bound follows by applying smoothness at the shifted sites $y_i+z-\sum b_jy_j$ and then Jensen's inequality. The lower bound uses the quadratic envelope of the lower convex hull of the data $(y_i,u_i)$, which has the required supporting planes. The objective is affine in the compact history Gram data and convex in the probability weights, so minimax supplies **one common** $b$. SDP duality gives the stated signs by cancelling the coefficients of the free $u_i$. Equivalently, for the endpoint take a reduced full flow and set $b_i=\lambda_{iN}$. Then

$$
Q=Q_h+\tfrac12\left(k-x_N+\sum_i b_i y_i\right)^2.
$$

Conversely, adding precisely those arcs to $N$ lifts **any** endpoint history certificate to a reduced full flow. Thus on an obstruction every such optimal certificate has zero returns and $0<a<1$. Indeed $a>0$ by terminal contact, and $a=1$ would give $y_N=0$ by the square at equality, contradicting $u_N>0$.

Let $\psi_i=\lambda_{\star i}$ for the history flow, $B_i=b_i+h_i\sum_{j>i} b_j$, $A_i=B_i+a\psi_i/(2U)$, and $d=1-a^2/(2U)$. The flow term is $R(g)-x_0\psi\cdot g$, where $R$ is its value at $x_0=0$. The squared residual is $(a x_0-(H-B)\cdot g)^2$. Substituting $t=x_0-\psi\cdot g/(2U)$, $v=(H-A)\cdot g$ and $J=R-(\psi\cdot g)^2/(4U)$ gives

$$
Q_H=Ud t^2+a t v+J-v^2/2.
$$

The test at $g=0$ excludes $d<0$. For $d>0$ the minimum over $t$ is $J-v^2/(2d)$. For $d=0$ one has $a>0$, so the linear term must vanish for every $g$. This gives $H=A$ and $J\ge0$, with no division by zero.

**All affine minimizers.** Set $C=\max_{\mathrm{histories}}\min_{i<N}u_i>0$, and choose $0<p<1$ with $p^2/2=(1-p)C$. The lower bound on any affine output already follows from two tests. The zero-gradient test above gives $U\ge a^2/2$. On a maximizing history for $C$, the certificate bounds $\sum b_i u_i$ plus a nonnegative quantity, so $U\ge(1-a)C$. Their maximum is minimized uniquely at $a=p$.

The dual of the $C$ game has probability weights $\beta_i$ for the constraints $u_i\ge c$ and flows $L$ with those finite net inflows. Slater holds by choosing $c$ strictly smaller than all lifted values at the strict history. Its certificate is $C x_0^2+\sum L_{ij}g_j(y_i-y_j)\ge0$. All $C$ maximizers have $u_i\ge C$, hence no dual returns to $\star$ and the sources $\alpha_i=L_{\star i}$ sum to one. At the lower bound $a=p$ and $d=0$. Dividing $b,\lambda$ by $1-p$ gives precisely a $C$ dual since $J\ge0$ is equivalent to nonnegativity of the unsquared flow bound for all $x_0$. Conversely scaling any optimal $C$ dual by $1-p$ gives a certificate at $p^2/2$ when $H=A$. This proves attainment and the claimed full set

$$
H_i=(1-p)\left(\beta_i+h_i\sum_{j>i}\beta_j+\frac{\alpha_i}{p}\right).
$$

For a fixed prefix these coefficients are independent of the prescribed last step. Intersecting with the earlier coefficient constraints and projecting the last coefficient gives a convex bounded set. Its closedness follows from continuity of the worst gap in $H$ by the compact history and probability representation. A linear image of a closed SDP face alone would not justify closedness. If the first $N-1$ coefficients agree with the steps, equality at each $C$ maximizer forces $x_r-H_r g_r=(1-p)\sum\beta_i y_i$ for $r=N-1$. Since $\beta_i>0$ implies $u_i=C$, interpolation gives

$$
(H_r-1)\Vert g_r\Vert^2\ge u_r-C+p(C+v_r)>0 .
$$

Thus the projected interval, if nonempty, lies entirely above one.

## 5. Prefix restriction and the remaining case

Assume $H=h$ at an affine optimum. Then $\alpha_i=p[h_i(p/(1-p)+\sum_{j\le i}\beta_j)-\beta_i]$. For $P=\lbrace 0,\ldots,r\rbrace$, $D=D_r$, $s=s_{r+1}$ and $\Phi=\sum_{i\in P}\alpha_i$ we obtain

$$
\Phi=2Cs+p\sum_{i\in P}\beta_i(s-D_i).
$$

If $h_r\ge D+1$, then $s\ge2D$, so $\Phi\ge4CD$. Test $g=\mathbf1_P$ in the $C$ certificate. The flow term is

$$
-\Phi x_0+\sum_{i\in P}\beta_iD_i+
\sum_{i\in P,j>r}L_{ij}D_i-s\sum_{i>r,j\in P}L_{ij}
$$

where $i>r$ and $j>r$ denote later finite sites only. Balance gives $\Phi=\sum_P\beta_i+\mathrm{out}-\mathrm{in}$ across that finite cut, so the constant term is at most $D\Phi$. At $x_0=2D$ this forces equality everywhere. Hence $s=2D$, every $\beta_i$ in $P$ is zero and no later site sends flow into $P$. All later $y_j$ vanish at this kernel vector. Differentiating in each later $g_j$ now gives $\sum_{i\in P}L_{ij}(2D-D_i)=0$. There is no term from differentiating the $y$ in arcs targeting the prefix because their starting sites are all in $P$ or at $\star$. Thus no flow leaves $P$ either, contradicting $\Phi>0$. This also covers the empty later block. The same proof works on an obstruction with any optimal certificate having $d=0$ after replacing $p,C$ by $a,U/(1-a)$. That normalized certificate can be an upper bound without being optimal for the $C$ game.

**A shorter check of the two prefix criteria.** Set $\Delta=\sum_i\beta_iD_i-1/(4C)$. In the $C$ certificate test all finite gradients equal to one. With no returns the form is $C(x_0-1/(2C))^2+\Delta$. Thus $\Delta\ge0$. Summing the affine output formula gives

$$
\sum_i H_i=(1-p)\left(1/p+\sum_i\beta_iD_i\right)
=\frac{p^{-2}-1}{2}+(1-p)\Delta.
$$

At an affine-optimal endpoint this yields $U-B=4UB(1-p)\Delta$. The scalar constant-gradient history with start $2D_{N-1}$ has smallest lifted value $D_{N-1}$ and gives $C\ge1/(4D_{N-1})$ after scaling. If equality holds, $\Delta\le0$ by $D_i\le D_{N-1}$, forcing $U=B$. Also, a linear functional equal to one on all gradients of a $C$ maximizer gives a scalar kernel vector with all gradients one, so again $\Delta=0$. This independently checks the functional criterion without needing a shifted maximizer.

**Boundary of the result.** An endpoint-optimal instance with every $a_i'=0$ minimizes the gap on the affine hull by convexity, forcing affine optimality. Conversely, the max–inf identity for affine weights gives a maximizing instance whose affine infimum equals the optimal value. If the endpoint is affine optimal it must attain that infimum on this instance, giving all zero directional derivatives. Under the simplex condition alone the derivatives may be strictly positive. For $d>0$ differentiating at equality gives $2Ux_0=a k+\sum\psi_i g_i$. Substitution into $k=x_N-\sum b_i y_i$ gives $d k=\sum (A_i-h_i)g_i$. With $r_i=1-A_i/h_i$, $r_{-1}=0$, summation by parts gives

$$
d\Vert k\Vert^2=-\sum_{i<N}(r_i-r_{i-1})a_i'>0 .
$$

This requires a negative increment with positive suffix derivative. The prefix estimates do not prove all increments nonnegative.

## 6. Additional checks from scalar histories

These observations emerged in the review. They should be checked separately if used as new claims.

**Weight before a long step.** For any endpoint certificate fix $h_r=1+t\ge1$. Keep $P,D$ from above. Set $\delta_i=D-D_i$ for $i\in P$, $m=\sum_{i\in P} b_i\delta_i$ and $A=a+\sum_{i\in P}b_i$ in this paragraph. Test $x_0=D$, $g=\mathbf1_P$. Then $y_i=\delta_i$ through $r$, $y_j=-t$ later and $x_N-\sum b_i y_i=-At-m$. The flow term by balance is

$$
-m-\sum_{i\in P,j\notin P}\lambda_{ij}\delta_i
-t\sum_{i>r,j\in P}\lambda_{ij},
$$

where the first sum permits a target $\star$ and the second uses finite $i$. Therefore $(At+m)^2+2m\le2UD^2$. In particular $h_r\ge D+1$ forces $\sum_{i\in P} b_i\le\sqrt{2U}-a$, including when $d>0$.

**Sharp final crossing.** Suppose an obstruction has an endpoint history certificate with $d=0$. Normalize as above using $p'=a$ and $C'=U/(1-a)$. The same $\Delta$ calculation applies with these replacements. If *any* maximizing endpoint history has all its earlier gradients mapped to one by a linear functional, then $J$ vanishes at the all-ones vector. Indeed $Q_h=J$ vanishes on each coordinate of that history and $J$ is positive semidefinite. Since $J$ is the minimum over the start of the scaled $C'$ certificate, $\Delta=0$ follows and contradicts $U>B$.

In particular, take a final step $1+t>1$, $D=D_{N-1}$ and $U=t^2/(2D^2)$. Starting at $D$ with derivative $z\mapsto\min(z,1)$ gives all earlier gradients one and ends at $-t$ with gap $t^2/2$. Scaling to unit start yields a maximizing history with the required functional. Hence any obstruction at this sharp final crossing requires $d>0$ for **every** optimal certificate. By the preceding summation formula some suffix derivative must then be strictly positive on each obstructing trajectory. This does not exclude such trajectories.


One can also read off the required terminal mass directly. On this unscaled crossing $x_0=D$, $k=-t$ with all earlier gradients one. Since no returns are possible, the start derivative gives $2UD=1-a-at$. Thus $a=(D-t^2)/(D(1+t))$. Its strict positivity forces $t^2<D$. The comparison $a<\sqrt{2U}=t/D$ is equivalent to $D<t(1+2t)$, exactly the above-benchmark inequality for this crossing.

## 7. Exact checks and coverage

Use Python 3.10 or later with assertions enabled. Run from the directory containing this report.

~~~sh
python3 -B check_affine.py
python3 -B check_review.py
~~~

The [submitted checker](check_affine.py) printed the first line below. The [independent reconstruction](check_review.py) printed the other two.

~~~text
Exact prefix tests 3600
Full quadratic probes and prefix tests (116, 13)
Terminal kernel distinction and exact output certificates passed.
~~~

The submitted script's count is $80\sum_{n=1}^9 n$. It checks algebraic identities on rational data. The $\alpha$ computed from the proposed coefficient equation need not be the nonnegative sources of the randomly generated flow. The script neither presumes nor proves that those data give optimal certificates. The last-demand test checks the final scalar simplification.

The independent script uses basis vectors and pair sums to compare homogeneous quadratic forms for six schedules of lengths one through six. Its flows include directed cycles, returns to the minimizer and terminal outflow. The script differentiates by exact symmetric differences, checks the shortcut and history reduction, and tests the prefix formula and scalar crossing slack on thirteen cuts. These flows test identities without assuming semidefinite feasibility. The script also checks actual sums of squares in the one-step boundary cases and for $(7/8,7/4)$. In the latter example $C=2/15$, $p=2/5$ and $U=B=2/25$. It verifies interpolation on the shifted maximizing trajectory with all suffix derivatives zero. The equality here is at the benchmark.

The review covers the analytic dual sections of the variation draft through the intermediate source, the two terminal notes and the output characterization. It does not reevaluate the later numerical examples in the variation draft. The universal mathematical conclusions above rely on paper arguments. This check does not address the gradient-norm question, rank-constrained variants, practical performance or novelty.

Reviewed input SHA-256 digests, before any integration edits, follow.

~~~text
ea5df68d68a1b5f9762751aff5026637f2944b18a20fdc892396c0629d3879c7  variation.md
0a45c230a718637b4c36264aca7e9b39c830dbd295821b9835f18a45180911bb  geometry/progress.md
683849bc09da37a7c6a493b09dc66d1d0a250e5570dd5d137fc3a23b5829f9c9  dual-next/terminal.md
f14c2162f2ad876627849187ac7fb3a482da2a72611f86e1d23257dbe89881e8  dual-next/affine-output.md
4c11780d9f8d2e075568927eb24412eb1017cac39b17651509b162e252f959ac  dual-next/check_affine.py
b34df062aa2c3ad77ea141358508ff7f616c849dabce3c1172f166f0b3ed1ded  stage-new/history.md
3ee2d3fd7cc36f75bab4861ca01b0f300469bbf52128294e15c585b8e35c5816  stage-new/summary.md
~~~
