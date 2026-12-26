# One square for every total degree on the square

ProgramComputer with OpenAI Codex, 26 December 2026 UTC. [Research issue 726](https://github.com/ProgramComputer/open-math-research/issues/726).

**Proposed computer-assisted proof, subject to the [arithmetic assumptions](audit.md).** The [independent assembly review](review.md) and the [arithmetic review](audit.md) describe their scope. **🟨 Partial Lean verification.** Lean verifies the [reduction](../lean/Reduction.lean) from rules on an open interval to the [original closed-interval objective](../lean/OriginalOCAD.lean). It also constructs the rules from the [intersection or path hypotheses](../lean/continuation.md). A [further reduction](../lean/start-rank.md) removes the leading-form rank assumption and derives initial nodes from orthogonality. Constructing the family and proving the exclusions still require verification. This page ties together the research arguments. Earlier statements about remaining degree ranges in the linked notes describe the state at that stage.

## 1. The claim and proof outline

A positive integration formula can bound the step size for a numerical conservation law. The obstruction is an extremum over **all** polynomials nonnegative on a square. Testing only squares turns this into a finite eigenvalue problem. The question is whether this simpler test ever allows too large a weight. The argument below uses the extremizing square to build a rule that tests every nonnegative polynomial. It gives no measured speedup or general stability guarantee. See [context and prior work](../screen.md).

Let $C$ denote area average on $[-1,1]^2$. Let $X,Y$ be the means of the two edge averages on $x=\pm1,y=\pm1$, respectively. Let $\mathbb P^k$ denote real polynomials of total degree at most $k$, and write $B_\theta=(1+\theta)X+(1-\theta)Y$.

**Theorem 1 (proposed).** Subject to the numerical hypotheses below, for each integer $k\ge8$, $n=\lfloor k/2\rfloor$ and $-1\le\theta\le1$,

$$
\inf_{0\ne p\in\mathbb P^k,\ p\ge0}\frac{C(p)}{B_\theta(p)}
=\min_{0\ne q\in\mathbb P^n}\frac{C(q^2)}{B_\theta(q^2)}.
$$

Nonnegativity is on the closed square. A zero denominator has value $+\infty$. A minimizing square on the right attains the infimum on the left.

This is the remaining ordinary total-degree part of [Cui, Ding and Wu, Conjecture 3.2, §3.7, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), with [Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16). The authors cover degrees through seven, both extreme weights and the tensor-product spaces. Korea Superintelligence Labs [reports the equal-weight cases at degrees eight and nine](https://lean.up.railway.app/papers/ocad-pk-v1.pdf). We require no input from that report. Those cases also follow by continuity from the unequal weights treated here. No priority claim is made.

**Plan.** Average reflections to remove the last odd degree. Start from an explicit product rule at one extreme weight. Its nodes are intersections of the square root $q$ with an auxiliary polynomial. Follow the intersections as the weight changes. The same determinant detects a vanishing weight or a collision. Hence we only have to rule out three simultaneous scalar equations. Small orders use polynomial certificates. In higher orders the challenge is to bound oscillating terms without losing their signs. The last two rows for each parity separate a finite calculation on a bounded angular domain from a comparison uniform in arbitrarily large degree.

| Half degree $n$ | Argument for the open weight interval |
|---|---|
| $4$ through $16$ | [Squared coordinates and polynomial identities](../central/continuous/continuous.md) |
| Odd $17$ through $31$ | [Exchange in both orders](../central/odd-exchange/exchange.md) |
| Odd $33$ through $255$ | [Full square, two weight intervals](../central/odd-exchange/full-square/sign.md) |
| Odd $257$ through $8189$ | [Exterior](../central/odd-exchange/finite-orders/outer/far.md) and [signed compact test](../central/odd-exchange/finite-orders/compact/compact.md) |
| Odd $8191$ and higher | [Ordered comparison](../central/odd-exchange/odd-transfer/README.md) and [upper tail](../central/odd-exchange/oddshift/README.md) |
| Even $18$ through $30$ | [Interior projections](../central/even-interior/interior.md) |
| Even $32$ through $254$ | [Two projections on a rectangle](../central/explicit/finite-angle/argument.md) |
| Even $256$ through $9458$ | [Exterior](../central/explicit/outer/outer.md) and [two arcs](../central/explicit/two-arcs/compact.md) |
| Even $9460$ and higher | [Angular comparison](../central/explicit/angle/README.md) and [upper tail](../central/explicit/integral/README.md) |

The even rows starting at 18 also use both axis exclusions in Section 3. Consecutive rows of each parity differ by two at their adjoining ends. Each $n$ covers both $2n$ and $2n+1$.

## 2. The reduction, including both endpoints

Exchange coordinates to take $u=|\theta|$. Use the ratio $t=(1-u)/(1+u)$. The number to compute on squares is the reciprocal of $(1+u)z(t)$, where

$$
z(t)=\max_{q\in\mathbb P^n,\ C(q^2)=1} (X+tY)(q^2).
$$

The area norm is definite since a continuous nonzero polynomial is nonzero on a relatively open part of the square. Its unit sphere is compact in this finite-dimensional space. Thus the maximum exists and is continuous in $t$. Indeed the supremum of $Y(q^2)$ on the same sphere is a finite Lipschitz constant. The constant polynomial gives $z(t)\ge1+t$.

**Lemma 2 (closure).** It suffices to represent $L=C-(X+tY)/z(t)$ through degree $2n$ by a nonnegative rule on the square for each $0<t<1$.

**Proof.** For each nonnegative test $p$ of degree at most $2n+1$, average over the two independent coordinate reflections. This preserves $C,X,Y$ and nonnegativity. It leaves only even exponents, hence degree at most $2n$. Therefore

$$
(X+tY)(p)\le z(t)C(p).
$$

For each fixed $p$ take limits to both endpoints. No choice of eigenvector need converge. For positive denominator the bound follows by division. A zero denominator gives no competing finite value. At each parameter a maximizing $q$ gives equality and a positive denominator. This includes $n=4$, even though the earlier small-order corollary stated only $n\ge5$. $\square$

For the formal reduction, the weights multiplying $X,Y$ in $L$ are $1/z,t/z$. The parameter called $a$ in [the Lean certificate](../lean/OpenTest.lean) is instead $1/((1+u)z)$. The latter multiplies the whole $B_u$. See the [verification record](../lean/verification.md).


## 3. Moving the integration rule

For $4\le n\le16$ the [small-order theorem](../central/continuous/continuous.md) proves precisely the open interval statement of Lemma 2. Its variables are the squared coordinates. Its identity certificates deal also with the fixed sides where one coordinate vanishes. We use the following argument in the original coordinates for the other rows.

**Lemma 3 (continuation).** On $0\le t<1$ take the analytic maximizing polynomial $q$ of degree $n$, normalized by $q(1,1)=1$, from the [angular argument](../central/angular.md). Suppose a polynomial $H$ of degree $n+1$, analytic in the parameter, satisfies

* $L(Hf)=0$ for $\deg f\le n-1$.
* $H,q$ have no common zero on the boundary of the square.
* At $t=0$, $q=D_n(x)/c_n$ and $H(x,y)=P_{n+1}(y)$ on every vertical line $D_n(x)=0$. Here $P_j$ is the Legendre polynomial with $P_j(1)=1$, $D_j=P_{j+1}'$ and $c_j=(j+1)(j+2)/2$.

At a point $(s,r)$ use polynomial divided differences

$$
d_x f=\frac{f(x,y)-f(s,y)}{x-s},\qquad
d_y f=\frac{f(s,y)-f(s,r)}{y-r}.
$$

Put $W(s,r)=L((d_x q)(d_y H)-(d_x H)(d_y q))$. If

$$
q(s,r)=H(s,r)=W(s,r)=0
$$

has no solution with $0<t<1$ and $|s|,|r|<1$, the hypothesis of Lemma 2 holds.

**Proof.** The maximization equation gives $L(qf)=0$ for all $\deg f\le n$ by varying the root polynomial in direction $f$. At zero the [product of the interior Lobatto rule and a Gauss rule](../central/path.md#4-continuation-of-the-nodes-and-weights) supplies $n(n+1)$ distinct simple interior intersections with positive weights. At one of these points the divided-difference determinant takes the value $J=q_x H_y-q_y H_x$. It vanishes at each other point. Indeed its matrix kills the nonzero column $(x-s,y-r)$ there by telescoping. Its degree is at most $2n-1$. These facts hold at every parameter for simple distinct intersections.

They imply that the evaluations are independent. Initially $q\mathbb P^n$ and $H\mathbb P^{n-1}$ are also independent as subspaces. No linear factor $x-s$ of $q$ divides $H$ by the third hypothesis. Hence a relation between their multiples would require a multiplier of $q$ divisible by $H$, beyond the allowed degree. A nonzero minor stays nonzero on an initial interval. The total codimension there is

$$
\binom{2n+2}{2}-\binom{n+2}{2}-\binom{n+1}{2}=n(n+1).
$$

Thus the evaluations span the annihilator of these multiples. Applying $L$ to the determinant gives each weight as $w=W/J$.

Continue the simple intersections by the analytic implicit function theorem. Each moment identity is analytic and holds on the initial interval. Thus it persists on the connected interval of continuation. In particular there is no need to assume independence of the two spaces all along the path. At a putative first stopping parameter $T<1$, pass to a convergent subsequence of the finite list of nodes and weights. The weights are bounded by $L(1)\le1$. The limiting nodes are interior by the boundary exclusion. Since $W=wJ$ still holds and $W\ne0$ there, each is simple with strictly positive weight. Two labels cannot coincide in the limit since local uniqueness would identify them before $T$. The implicit function theorem now extends all the branches, a contradiction. This proves the lemma. $\square$

**The choices of $H$.** Write $\alpha=1/z$, $\beta=t/z$. Let $I$ be the uniform probability integral on $[-1,1]$ and $E$ the mean of the endpoint values. Write $\mu_h=I-hE$ and $F_j(h,x)=(1-hc_j)P_j(x)+hD_j(x)$. Each $F_j$ is orthogonal under $\mu_h$ to lower degrees and has endpoint value one. We use

$$
L=\mu_\alpha\otimes\mu_\beta-\alpha\beta E\otimes E.
$$

For odd $n$, let $R$ reproduce corner evaluation at $(1,1)$ under the product form on the block even in $x$ and odd in $y$ through degree $n$. Put

$$
H=(1-\alpha\beta R(1,1)) F_{n+1}(\beta,y)+\alpha\beta\thinspace  yR(x,y).
$$

The second term cancels the corner correction. The [odd auxiliary proof](../central/path.md#2-the-auxiliary-polynomial) gives analyticity and annihilation. Its [endpoint-kernel estimate](../central/path.md#3-the-two-remaining-sides) gives $H(x,\pm1)\ge1/16$.

For even $n$, use

$$
H=F_{n+1}(\beta,y)-(1-e)y F_n(\alpha,x)-eF_{n-2}(\alpha,x)F_3(\beta,y).
$$

Take $e$ from [equation (1) of the horizontal bound](../central/effective-even/horizontal.md), with its $a,b$ equal to $\alpha,\beta$. This analytic function has $e(0)=0$ and $0\le e<1$ by the [finite](../central/effective-even/finite.md) and [large-degree](../central/effective-even/horizontal.md) estimates. Every product has factor degrees adding to $n+1$. Against a test monomial through degree $n-1$, one factor is therefore orthogonal. The auxiliary vanishes at the corners. The [modified construction](../central/bend/bend.md#1-restoring-one-degree-of-freedom) proves the side condition. This modification matters. A [negative weight](../central/axis-even/axis.md) at $n=74$ rules out using $e=0$ throughout. The constant tuning in the illustrative repair is also distinct from the analytic choice here.

In both cases the angular proof excludes $q=0$ on $x=\pm1$. At zero $F_n(1/c_n,x)=D_n(x)/c_n$ and the starting conditions hold. For even $n$, the [horizontal exclusion](../central/effective-even/finite.md) and [vertical exclusion](../central/effective-even/vertical-finite.md) treat the axes, including their large-order arguments from $n=512$. For odd $n$ we retain the axes until handled by the corresponding test. In the links $H$ is usually called $B$ or $B_e$.

## 4. Excluding simultaneous zeros

Throughout this section $N=n+1$, $M=N(N+1)/2$ and $\delta=z-M$. Write $n=2m-1$ for odd $n$ and $n=2m$ for even $n$. In the early [exchange proof](../central/odd-exchange/exchange.md) the letter $N$ instead denoted $M-(n+1)$.

The determinant is needed **only at common zeros**. Adding multiples of node equations can change its value elsewhere. This freedom helps because the leading oscillatory term can have the wrong sign far from the nodes. For odd $n$, multiplying the odd row by its own variable makes the two rows reproduce the same corner functional below the top layer. Their difference then leaves only that layer. The [exchange identities](../central/odd-exchange/exchange.md#1-from-the-original-question-to-two-even-rows) include the reflection factor and treat a zero first coordinate without dividing by it. For even $n$, [two projections](../central/explicit/projection.md) use the value and derivative of the Legendre wave together. The auxiliary correction affects two low moments. These terms must be kept. The tests in each range are necessary consequences of a triple. We exclude a triple by bounding those tests away from zero.

**The smaller finite ranges.**

* For odd $17\le n\le31$, use both orders of the [exchange test](../central/odd-exchange/exchange.md). For odd $33\le n\le255$ the [full-square inequality](../central/odd-exchange/full-square/sign.md) suffices in the original order. The analytic parameter used near equality goes down at least to $t=1/4$. To reach the starting rule, the [second interval](../central/odd-exchange/full-square/review.md) uses $t=(1+\cos\omega)/8$ for $0\le\omega\le\pi$. This interval is needed for every $17\le m\le128$.
* For even $18\le n\le30$ the [interior test](../central/even-interior/interior.md) changes projection at $t=1/4$ to avoid a small denominator. For even $32\le n\le254$ the [finite-angle argument](../central/explicit/finite-angle/argument.md) changes parameter instead. Denote its scalar $q$ by $\xi=(z-tM)/t$, to distinguish it from the square root. The exponential coordinate starts no higher than the minimum required $\xi$ and reaches $11M$. The second coordinate $w=M/(M+\xi)$ covers $0\le w\le1/12$, exactly the missing end. Both tests use the same modified $H$ as Lemma 3.

**Angular domains for the larger orders.** After reflections let $A_1=N\arccos |s|$ and $A_2=N\arccos |r|$. Sort them as $b\le a$. The column has angle $b$, the row has angle $a$. Write $S=N\sin(b/N)$ and $R=N\sin(a/N)$. These are the radii. The real radial integral below is in **order 1** for $A_1\ge A_2$ and **order 2** for $A_2\ge A_1$. On the diagonal use either. In odd-degree terminology these are the reversed and original exchange, respectively. The weights on the column and row are $(t,1)$ in order 1 and $(1,t)$ in order 2.

The diagram lists the bounds after the exterior exclusions. Angle bounds and radius bounds differ.

```text
                           sorted angles b ≤ a
                      ┌─ odd   257 … 8189    a < 173, a > 3.2, b > 1.25
   finite rectangles ─┤
                      └─ even  256 … 9458    1 < S ≤ R < 220
                                            a < 265 or a < 228
                      ┌─ odd   from 8191     split into interior and exterior
   uniform estimates ─┤                      at the radii and angles below
                      └─ even  from 9460     1 ≤ b ≤ a ≤ 513
```

For odd $257\le n\le8189$ use the [quarter-square bound](../central/odd-exchange/finite-orders/outer/quarter.md), the [exterior estimate](../central/odd-exchange/finite-orders/outer/far.md) and [Lemma 1 of the compact test](../central/odd-exchange/finite-orders/compact/compact.md). This includes the axis exclusion. For even $256\le n\le9458$, the [phase estimate](../central/explicit/phase/horizontal.md) gives $r>1/2$ in the reflected quadrant. The [exterior estimate](../central/explicit/outer/outer.md) bounds the radii. Since $N\arcsin(220/N)$ decreases with $N$, the upper angle 265 works for $128\le m\le255$ and 228 for $256\le m\le4729$. The [two-arc computation](../central/explicit/two-arcs/compact.md) uses these two meshes.

**Why the finite computations keep signs.** Replacing every term by its absolute value loses cancellations. Instead relax monotone coefficients by averaging over a threshold. For example, for four increasing retention probabilities $.1,.4,.7,1$ and increasing switch probabilities $.2,.3,.6,.9$, thresholds $.35,.5$ keep indices 2 through 4 and switch from formula $K$ to $L$ at 3. The signed sum is

$$
F_2^K+F_3^L+F_4^L
=\sum_{i\ge2} F_i^K+\sum_{i\ge3}(F_i^L-F_i^K).
$$

Two independent uniform thresholds give the original weighted average by linearity. This explains why only one switch is needed in [Lemma 5 of the even test](../central/explicit/two-arcs/compact.md#23-averages-of-cutoffs). Decreasing retention probabilities give prefixes. Fix the cutoffs and the unit direction **before** interpolation. After the specified corrections are charged, the relaxed expression for each choice is affine in the weight and can be checked at the endpoints. Taking the minimum after a uniform interpolation bound is valid. Interpolating the minimum itself need not be. See also the [odd compact test](../central/odd-exchange/finite-orders/compact/compact.md) and its [review](../central/odd-exchange/finite-orders/review/README.md).

## 5. The two infinite tails

In this section $I$ is the [real radial integral](../central/explicit/limitgap/README.md#1-the-radial-integral), evaluated at the two angles and in the order of Section 4. In the limit the Legendre recurrences become differential equations in the fraction of the total degree used in one coordinate. The estimates below compare the **finite** expressions to that integral, retaining the error at the first order where the comparison is used. Pointwise asymptotics would not justify this step.

**Odd tail.** For $8192\le N\le2^{28}$ use the [ordered estimate and its two regions](../central/odd-exchange/odd-transfer/README.md#3-two-regions). The positive leading term exceeds $.356$. The exterior cost is below $.3541$ if $249\le R\le512$ and $1\le S\le32$, or if $512\le R\le8192$ and $1\le S\le1024$. The interior comparison costs less than $.1796$ when $1\le b\le32$ and $b\le a\le250$, or $32\le b\le a\le513$. These regions overlap sufficiently since $N\sin(250/N)>249$, $N\sin(513/N)>512$ and $S\le b$. In the interior the [recorded losses](../central/explicit/integral/direct.txt) in both orders must be below $.134$. Using [the separate allowances](../central/explicit/integral/radial.md#4-the-test-on-the-samples),

$$
-tI < .134+.032+.0001+.0041+.004 < .175,\qquad
.356-.1796-.175>0.
$$

For $N\ge2^{28}$ the [shifted comparison](../central/odd-exchange/oddshift/README.md) applies. At $a\le513$ use $tI>-.20$. At $a\ge513$ use the separate [large-angle estimate](../central/odd-exchange/oddshift/exterior.md) giving $|I|<.32$. The leading one then retains a positive margin $1-.32/.358-.041>0$.

**Even tail.** For $N\ge9461$ the [sharper localization](../central/explicit/sharpen/README.md) and the [small-weight extension](../central/explicit/sharpen/small.md) put both radii in $(1,512)$. Thus $1\le b\le a\le513$. Set $d=z-tM$ and $\rho=\delta(z-t)/(d(z-1))$. At a triple [the projection](../central/explicit/projection.md) $Y_N$ must vanish. For $9461\le N<2^{20}$, the [two endpoint terms](../central/explicit/angle/review.md#2-why-the-margin-suffices) give $t(1+\rho)/\delta>.3565$. Use the following comparison on a common angular rectangle for all error terms,

$$
\left|\frac{Y_N-1-\rho}{\delta}-I\right|<.145.
$$

The [derivation](../central/explicit/angle/review.md) is part of this argument. In brief, compare the backward transfer with its continuous evolution, keep the cancellation at the short end of a column, then sum the centered-cell quadrature errors. The first-order effect of displacing a sample is a boundary difference. Summation cancels its internal endpoints. Four details of the [corrected estimates](../central/explicit/angle/review.md#1-changes-from-the-unsigned-draft) are essential.

1. In the second order of the comparison the vertical angle $a$ contributes $16\epsilon(a\epsilon)^2$ to `de`, where $\epsilon=1/N$.
2. The short column estimate `dx` must cover heights over the entire sampled interval, using `dE/v.col`.
3. The shift boundary term uses the height at the rightmost sample. Its variation bound is `2.5*A*dg*ta`.
4. The discrepancy in the coefficient multiplies the finite row height, so `dk` multiplies `A*ta*v.Y+v.d*v.Z`.

The [integer check](../central/explicit/angle/fixed.cpp) combines these changes with both ends omitted from the quadrature. The [independent review](../central/explicit/angle/report.md) checks the resulting bound. Consequently

$$
\frac{tY_N}{\delta}>.3565-.20-.145=.0115.
$$

For $N\ge2^{20}$ instead apply the [uniform comparison](../central/explicit/limitgap/README.md) to $Y_N/(1+\rho)$. The lower bound $1-.267-.20/.358>0$ suffices. Both bounds contradict a triple. Thus the numerical and analytic exclusions supply Lemma 3 in all the remaining rows of the table. Together with the small orders and Lemma 2 this proves Theorem 1 under the stated arithmetic hypotheses. $\square$

## 6. How to check the computation

Start with the [audit by degree range](audit.md), including the [completion supplement](audit.md#completion-after-the-audit). It distinguishes exact integer enclosures, estimates depending on floating-point behavior, tests of the actual special-function inputs and checks of saved summaries. It identifies the programs and logs by range. Each linked proof in the coverage table gives its own build and run instructions or points to its reproduction record. Use the ordered products for both the finite-angle and radial calculations. These two choices remove the matrix-library accuracy hypotheses. Keep the scalar arithmetic hypotheses. The [independent review](review.md#computations-and-limitations) records what was replayed. A full formal proof still needs to discharge the [path hypotheses](../lean/PathTest.lean), supply the [pointwise data](../lean/NodeTest.lean) or otherwise establish the open-weight rules.
