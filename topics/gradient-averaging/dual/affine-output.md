# The set of minimizing affine outputs and a prefix restriction

Partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). Use the model and the min-of-lifted-values game from [the history note](../history.md). No novelty or formal verification claim. The general objective-gap converse remains open.

The history result gives the optimal affine *value*. The argument here recovers **every affine output attaining it** from the dual of the smaller game. It also gives a restriction on possible counterexamples. A counterexample with directional derivatives zero towards every earlier iterate would have to satisfy the affine test. In particular each step would have to be strictly smaller than two plus the sum of its predecessors.

## An output criterion

Let $N\ge1$. The finite history consists of sites $0,\ldots,N-1$. Include also $\star$ with all data zero. Write $x_{i+1}=x_i-h_i g_i$, $y_i=x_i-g_i$, $u_i=f_i-\Vert g_i\Vert^2/2$. Feasible data satisfy $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)\ge0$. Use all finite dimensions and $\Vert x_0\Vert\le1$. Every affine combination of visits has a unique coefficient representation

$$
z_H=x_0-\sum_{i<N}H_i g_i
$$

as a formal expression, since all $h_i>0$. The convex combinations correspond to $1\ge H_0/h_0\ge\cdots\ge H_{N-1}/h_{N-1}\ge0$. The endpoint has $H_i=h_i$.

For a proposed bound $U>0$, the history minimax identity and semidefinite duality give the following exact condition for $W(z_H)\le U$. There must be numbers $b_i\ge0$ with $a=1-\sum_i b_i\ge0$ and nonnegative flows $\lambda_{ij}$ on distinct history pairs including $\star$, of net inflow $b_i$ at each finite site. The remaining condition is nonnegativity of the following quadratic form in arbitrary scalar $x_0,g_i$:

$$
U x_0^2+\sum_{i,j}\lambda_{ij}g_j(y_i-y_j)
-\frac12\left(z_H-\sum_{i<N}b_i y_i\right)^2\ge0.
$$

Put $\psi_i=\lambda_{\star i}$ and define

$$
R(g)=\sum_{i,j}\lambda_{ij}g_j(y_i-y_j)\bigg|_{x_0=0},
\qquad B_i=b_i+h_i\sum_{j>i}b_j,
\qquad A_i=B_i+\frac{a\psi_i}{2U}.
$$

For fixed flows and $b$, this is a direct description of all eligible outputs. Put $d=1-a^2/(2U)$ and $J(g)=R(g)-(\psi\cdot g)^2/(4U)$. Necessarily $d\ge0$. If $d>0$, the test is

$$
((H-A)\cdot g)^2\le2d J(g)\quad\text{for every }g\in\mathbb R^N.
$$

If $d=0$, the test is $H=A$ and $J\ge0$. Indeed, put $t=x_0-(\psi\cdot g)/(2U)$. The dual quadratic becomes

$$
U t^2+J(g)-\tfrac12\big(a t-(H-A)\cdot g\big)^2.
$$

Minimizing in $t$ proves both cases, including the zero-diagonal case where the linear term must vanish.

## All affine minimizers

Let $C=\max_{\text{histories}}\min_{i<N}u_i$ and $p\in(0,1)$ satisfy $p^2/2=(1-p)C$. As proved in the history note, $C>0$ and $p^2/2$ is the optimal affine gap. An optimal dual of $C$ consists of a probability vector $\beta$ on the finite sites, and nonnegative history flows $L_{ij}$ with finite net inflows $\beta_i$ and

$$
C x_0^2+\sum_{i,j}L_{ij}g_j(y_i-y_j)\ge0
$$

for arbitrary scalar data. This is the SDP dual obtained by maximizing $c$ with the inequalities $u_i\ge c$ in addition to interpolation and the radius bound. The history Slater example with $c$ sufficiently small ensures attainment. All maximizing histories have $u_i\ge C>0$. Complementary slackness therefore excludes every arc to $\star$. The numbers $\alpha_i=L_{\star i}$ sum to one.

**Theorem 1.** The affine outputs attaining $p^2/2$ are exactly those given by some optimal dual of $C$ through

$$
H_i=(1-p)\left(\beta_i+h_i\sum_{j>i}\beta_j+\frac{\alpha_i}{p}\right).\tag{1}
$$

To prove necessity, take an optimal output and a certificate from the preceding criterion at $U=p^2/2$. The scalar test with unit start and all earlier gradients zero gives $a\le p$. On a history attaining $C$ the history-envelope bound for these same weights gives

$$
p^2/2\ge\sum_{i<N}b_i u_i+\tfrac12\left\Vert z_H-\sum_{i<N} b_i y_i\right\Vert^2\ge(1-a)C.
$$

Thus $a\ge p$ and equality holds throughout. This gives $d=0$. Divide $b,\lambda$ by $1-p$ to get $\beta,L$. Since $J\ge0$, completing the square back in $x_0$ shows that $\beta,L$ certify $C$. The identity $H=A$ gives (1). Conversely scale any optimal dual of $C$ by $1-p$, take $a=p$, and use (1). Then $d=0$, $H=A$ and $J\ge0$ by the $C$ certificate. This proves sufficiency.

A useful point is that $C,\beta,L$ are computed from the first $N-1$ steps alone. Only the last visit depends on $h_{N-1}$, and that step does not appear on the right of (1) since the corresponding tail sum is empty. For any fixed positive prefix the set of terminal steps making the endpoint affine optimal is a compact interval, possibly empty or a single point. Indeed, intersect the optimal dual face with (1) for $i<N-1$, demanding $H_i=h_i$. Project to $H_{N-1}$ by (1). This gives a convex subset of $[0,(1-p)(1+1/p)]$. Closedness follows from continuity of $W(z_H)$ in $H$, for example by the compact history-envelope representation. In fact all its elements exceed one. To see this, put $r=N-1$ and allow $H_r$ to be any real number while the earlier coefficients equal the prescribed steps. Equality on every $C$-optimal history gives

$$
x_r-H_r g_r=(1-p)\sum_{i<N}\beta_i y_i.
$$

Every positive $\beta_i$ requires $u_i=C$. Interpolation gives $g_r\cdot y_i\le u_i+v_r$, where $v_r=g_r\cdot y_r-u_r\ge0$. Taking the inner product above with $g_r$ yields

$$
(H_r-1)\Vert g_r\Vert^2\ge u_r-C+p(C+v_r)>0.
$$

Thus the full projected interval is valid for positive terminal steps.

## What affine optimality forces

Write $s_i=\sum_{j<i}h_j$ and $D_i=1+s_i$. Let $B=1/(2+4s_N)$, and hereafter write $U$ for the endpoint worst gap. Suppose the endpoint is affine optimal. From (1),

$$
\alpha_i=p\left[h_i\left(\frac{p}{1-p}+\sum_{j\le i}\beta_j\right)-\beta_i\right].\tag{2}
$$

**Theorem 2.** Every step must satisfy $h_r<D_r+1$. If moreover $U>B$, then $C>1/(4D_{N-1})$.

For the strict step restriction suppose $h_r\ge D_r+1$ and put $\Phi_r=\sum_{j\le r}\alpha_j$. Summing (2) gives

$$
\Phi_r=2C s_{r+1}+p\sum_{i\le r}\beta_i(s_{r+1}-D_i)\ge4C D_r.
$$

Test the $C$ dual on $g_i=1$ through $r$, $g_i=0$ later. Its quadratic is

$$
C x_0^2-\Phi_r x_0+\sum_{i\le r}\beta_i D_i
+\sum_{i\le r<j<N} L_{ij}D_i
-\sum_{j\le r<i<N}L_{ij}s_{r+1}.
$$

The two sums crossing the cut involve only finite sites. This expression follows by summing the net balances in the prefix and using $y_i=x_0-D_i$ through $r$ and $y_i=x_0-s_{r+1}$ later. Since $D_i\le D_r$ in the prefix and $s_{r+1}>D_r$, the constant term is at most $D_r \Phi_r$. At $x_0=2D_r$ the nonnegativity of the dual forces $\Phi_r\le4C D_r$. Thus equality holds, $s_{r+1}=2D_r$, all $\beta_i$ in the prefix vanish and no flow enters the prefix from a later site.

The scalar test is now in the kernel. Each later $y_j=0$, whereas each earlier $y_i=2D_r-D_i>0$. Differentiate the dual in any later $g_j$. The terms coming from changes to $y$ vanish because any target of nonzero gradient is in the prefix and all arcs into the prefix start there or at $\star$. Thus the derivative is $\sum_{i\le r}L_{ij} y_i$ and must vanish. This leaves no outgoing flow from the prefix to later sites. Net balance contradicts $\Phi_r>0$ since the prefix contains no demand. For an empty later set the same balance already contradicts $\Phi_r>0$.

This prefix argument also applies to any obstruction admitting an optimal endpoint certificate with $d=0$ in the first criterion, even before identifying an affine optimum. Indeed the [previous argument](terminal.md) gives $u_i>0$ throughout and hence excludes arcs to the minimizer. To see this directly for the history certificate, evaluate it at the obstructing history. Its envelope value at $x_N$ is at least its observed gap $U$ and at most the uniform upper bound $U$. Every inequality in the certificate is therefore tight. The same argument gives $a<1$ since $a=1$ would make $y_N=0$ by the envelope minimization, contrary to $u_N>0$. Replace $p,C$ in the prefix test by $a,U/(1-a)$ and normalize the flows by $1-a$. Their certificate is still valid, although $U/(1-a)$ need not be the optimum of the minimum-lifted-value game. Thus a schedule with any $h_r\ge D_r+1$ would require $d>0$ for every optimal endpoint certificate if there were an obstruction.

For the second assertion put $D=D_{N-1}$. The scalar constant-gradient history with start $2D$ and unit gradients has $u_i=y_i=2D-D_i$. Dilation gives $C\ge1/(4D)$. If equality holds then every optimal dual has $\beta_{N-1}=1$, since this history has its unique minimum there. Sum (2) to obtain

$$
1=2C s_N+p(h_{N-1}-1).
$$

Using $p^2=2(1-p)C$ gives $1+2s_N=1/p^2$, hence $U=B$. This proves the strict claim.

An endpoint obstruction with every suffix derivative zero is automatically affine optimal by convexity on the affine hull. More generally any endpoint minimizer over all fixed affine weights has such a worst-case trajectory, by the history minimax identity for affine weights, or by the construction from a $C$-optimal history with a common perpendicular shift. These restrictions do not yet rule out a maximizer at the endpoint with merely nonnegative suffix derivatives and some strictly positive ones.

There is a second test involving only the prefix. If **any** $C$-maximizing history has a functional taking value one on all its gradients, then an affine-optimal endpoint must have $U=B$. To see this, take the common-perpendicular-shift construction from the history note on this history. Its best affine gap is $p^2/2$. Thus the endpoint attains this value on the resulting instance if it is affine optimal. The terminal gradient is nonzero and orthogonal to the span of all earlier gradients by the first-order condition for an affine minimum. Extend the functional on the finite history gradients, rescaling to absorb the dilation, by value one on this new gradient. The [affine-hull obstruction](variation.md) then excludes $U>B$. In particular it suffices to find a $C$-maximizer whose distinct gradients are linearly independent. This test concerns a shorter optimization problem than the original one and requires no endpoint optimizer as input.

## What remains in the case $d>0$

At a maximizing endpoint under a certificate with $d>0$, equality in the square completion and the endpoint history-envelope identity give

$$
d k=\sum_{j<N}(A_j-h_j)g_j.
$$

Indeed the minimizing history weights represent $k=x_N-\sum_i b_i y_i$. The $x_0$ derivative gives $2U x_0=a k+\sum_i\psi_i g_i$, yielding the displayed equation. Define $r_i=1-A_i/h_i$ and $r_{-1}=0$. The suffix inequalities $a_i'=k\cdot(x_i-x_N)\ge0$ would give

$$
0<d\Vert k\Vert^2=-\sum_{i<N}(r_i-r_{i-1})a_i'.
$$

There must therefore be some strictly negative increment with strictly positive corresponding suffix derivative. The prefix test bounds cumulative source flows. I did not obtain the required comparison of adjacent individual source weights $\psi_i$ from it. A general proof would need a further restriction on these increments or a different use of the minimizing-face constraints.

## Checks and limitations

The argument uses the unrestricted SDP and the history-envelope minimax theorem. The certificate equivalences follow by identities of homogeneous quadratic forms. No Lean or Rocq coverage is claimed. Running `python3 -B check_affine.py` checks the quadratic elimination, coefficient conversions, scalar prefix test and last-demand identity by exact rational arithmetic. It printed `Exact prefix tests 3600`. These algebra checks do not establish the optimization claims on their own. The [independent check](review.md) includes a restriction on obstructions at sharp final crossings.
