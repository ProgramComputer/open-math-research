# Independent mathematical review of the output-weight results

Agent-assisted review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. The reviewer did not develop the submitted arguments. This is an independent review of partial results, with authorship visible. There is no Lean or Rocq proof claim.

**Verdict.** The separation test, minimax identity, lifted SDP, affine optimum and three-step dimension separation pass mathematical review. Two scope clarifications are given below. The three-step schedule satisfies the objective-gap converse in unrestricted dimension. Its scalar endpoint attains the benchmark. The example rules out replacing the unrestricted endpoint optimum with the scalar optimum in the proposed obstruction test. It leaves the all-schedule converse open.

## Scope and original definitions

I checked [Luner and Grimmer, arXiv v4, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12) and the [anonymous release of 20 December 2026, §2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) and [§15, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The target is the objective gap compared to the actual worst endpoint, with one fixed probability vector across all finite dimensions. Luner and Grimmer's displayed Conjecture 3.3 uses a different comparison. The anonymous release uses twice the normalized gap. Dividing that score and its benchmark by two gives exactly the quantities in these notes. The positivity of every step matters for the affine parametrization and uniqueness on the Huber example.

## Separation and interpolation

In [the separation note](summary.md), applying unit descent to the function after subtracting the tangent at site $j$ gives the claimed ordered-pair inequality. In the reverse direction, the affine supports at the lifted sites $y_i$ have the specified heights $u_i$ by exactly those inequalities. The quadratic envelope interpolates them because $g_i=x_i-y_i$ satisfies the minimizer condition at $y_i$. Monotonicity of the subgradient gives a nonexpansive gradient. The zero site forces a global minimum of value zero. These statements hold in any Euclidean realization of the Gram matrix.

The growth bound on the trajectory controls all Gram entries and values, so the feasible face is compact. Separation from the closed orthant works for its convex image. The separating normal has nonnegative coordinates since the orthant is a cone. Near the face the reduction is at least $e\delta/2$. Away from it, the disturbance is at most $(e+e^2/2)M^2\le\eta/2$. This proves a strict uniform improvement. In the other direction one maximizing trajectory with all suffix signs nonnegative defeats every fixed average by the tangent inequality.

**Scope clarification.** With a lower rank constraint the proof tests the convex hull of the maximizing image. The argument alone does not give a specific lower-dimensional gap example that requires several maximizing trajectories. Phrase this as a limitation of the argument unless such an example is supplied.

For a shorter proof of the history upper bound, fix $b$ and put $z_i=z+y_i-\bar y$. Their barycenter is $z$. Smoothness at $x_i$ gives $f(z_i)\le u_i+\Vert z_i-y_i\Vert^2/2$. Convexity and averaging yield exactly the claimed upper bound. The lower construction uses the closed convex hull of the lifted data with the upward ray. All prescribed supporting planes remain below this hull and touch it at the prescribed heights. This gives one envelope attaining the bound simultaneously for all $z$. The minimizing lifted point is unique by strict convexity even when $b$ is not unique. At a maximizing endpoint, equality with the dominating envelope implies equality of gradients, and the suffix inequalities give the nearest-point condition.

## Minimax and the SDP

In [the history note](history.md), $K$ is compact convex, and $Q$ is continuous, affine on $K$ and jointly convex in $(\sigma,b)$. Sion's theorem needs only the compact maximizing side here. At fixed $\sigma$ the exchange with $b$ yields the worst gap for that output. Exchanging with $(\sigma,b)$ jointly gives the worst hindsight value because one history envelope attains the bound for every output at once. The pointwise infimum on $K$ is upper semicontinuous and has a maximum.

**Scope clarification.** Write the hindsight quantity explicitly as $\max_{\text{instances}}\inf_{\sigma\in S} f(z_\sigma)$. An arbitrary closed convex $S$ may give an unattained inner infimum on an individual instance. For example take $N=2$, $h_0=h_1=1$, $x_0=1$, $f(x)=x^2/2$ and $S=\lbrace (s,t,1-s-t):s>0,\ t\ge1/s\rbrace$. Both later points vanish. The infimum $0$ over this closed convex set is approached as $s$ decreases to zero. This issue does not affect the attained outer minimum or the equality of values.

The strictly feasible quadratic construction works. Choose positive initial coordinates if describing them as decreasing. The interpolation slack between distinct sites for a Hessian $A$ is $\langle x_i-x_j,A(I-A)(x_i-x_j)\rangle/2>0$. The evaluation matrix is nonsingular by the polynomial degrees and distinct eigenvalues. Thus the history gradients are independent. The output map has injective linear part on the weight differences of sum zero, giving coercivity uniformly over the compact $b$ simplex on this one history. This establishes outer attainment even for unbounded closed $S$. Any history can be realized in dimension $N+1$, with the history envelope in that same dimension.

For the dual, add to $Q$ the interpolation slacks multiplied by $\lambda_{ij}$ and the radius slack multiplied by $t$. The coefficient of finite $u_j$ is $b_j+\sum_i\lambda_{ji}-\sum_i\lambda_{ij}$. Cancellation gives incoming minus outgoing equal to $b_j$, with the star equation determined by summation. The remaining matrix coefficient of the positive semidefinite Gram variable is

$$
\tfrac12 cc^{\mathsf T}-tEE^{\mathsf T}-\sum_{i,j}\lambda_{ij}A_{ij}.
$$

It must be negative semidefinite. This gives the displayed block matrix with bottom entry $2$. The strictly feasible history gives primal Slater after omitting self-pairs. Compactness gives a finite value. Hence dual attainment for the optimal fixed pair of weights gives joint attainment. [The numerical program](output_sdp.py) uses the same column-minus-row balances and the same block signs. Its final coordinate denotes the last output site for $\sigma$ and the minimizer for $b$. A short comment distinguishing these two uses would help readers.

## Affine optimum

The successive differences span the finite history gradients, so the output set is exactly the specified affine space. All finite $y_i$ have the same perpendicular component $w$. The squared distance remaining after optimizing the output is $b_\star^2\Vert w\Vert^2$. Projecting all finite points by subtracting $w$ leaves the interpolation data unchanged in every gradient inner product, including those against the minimizer. If the projected start vanishes then the projected trajectory stays zero, by interpolation with the minimizer and induction. Otherwise scaling to a unit projected start gives the claimed inequality for $\min u_i$.

For the upper bound take $q=p$ and use $(1-p)C=p^2/2$ on the two orthogonal components. A shallow positive quadratic gives $C>0$, and the defining equation has just one root in $(0,1)$. Equality at $C$ requires a unit start in the gradient span, since otherwise the projection and scaling would improve it. That span has dimension at most $N$, so the added perpendicular coordinate is available. The new scalar objective has derivative $-\rho C+(1-\rho)q$, vanishing at $q=p$ for the stated $\rho$. Its value there is $\rho p^2/2+(1-\rho)p^2/2$. The minimax identity completes the proof for fixed affine weights. This proof supplies no sign constraint on those weights.

## Three-step reconstruction

I started from the smooth convex problem in [the example](gap-example.md). The scalar derivative lies between zero and the current coordinate in the oriented positive half-line. Both the derivative and the identity minus the derivative are nondecreasing. Thus magnitudes do not increase for the three steps, and a zero hit gives a zero endpoint. On a suffix on one side, every gradient magnitude dominates the final one. Integrating the smaller of that magnitude and the distance from zero gives the stated suffix bound. The no-crossing Huber trajectory attains $5/108$ and has strictly larger value for each nontrivial average.

A crossing at step two covers all patterns ending in a crossing. The other crossing patterns have only step zero, only step one, or both. For the middle case the maximum of $\min(g_0,1-9g_0/5)$ is $5/14$. In the two-crossing case $x_0\ge x_2\ge x_3>0$ and the residual ordering gives $x_0-g_0\ge x_2-g_2\ge x_3$. Substitution gives $x_3\le(9/10)(4/5-9x_3/5)$, hence $x_3\le36/131$. The four gap bounds in that order are $1/50,2/45,405/26656,648/17161$, all below $5/108$.

For the higher-dimensional instances, completing the square in the maximization over $C$ gives projection onto $C$. Its variational inequality implies nonexpansiveness. The two maximizing-vector comparisons give differentiability with gradient equal to the projection, and $0\in C$ supplies a zero minimum. Testing every vertex therefore verifies each prescribed gradient in the original class. I recomputed the iterates, all projected products, function values and all ordered interpolation inequalities including the minimizer. The plane gives $119/2000$. The four-dimensional Gram matrix has the stated positive leading minors. Its endpoint gives $951/20000$ with suffix products $(2895,69,1608)/100000$. These are strictly positive.

For the upper certificate, the displacement is $(x_1-x_3)/10$. The nonnegative interpolation multipliers cancel every free function value, and the minimizer value is fixed at zero. I recovered the printed matrix by evaluating the remaining scalar quadratic on basis vectors and pairwise sums, then computed leading minors by positive pivots. All entries and minors agree. Applying the resulting inequality coordinatewise bounds the Taylor majorant by $7\Vert x_0\Vert^2/125$. This also bounds the restricted endpoint because its linear contribution toward $x_1$ is nonnegative. The exact comparison is

$$
5/108 < 951/20000 \le V \le 7/125 < 119/2000 \le U .
$$

## Reproduction and readability

Run the following commands in this folder with Python 3 and its standard library.

```sh
python3 check_gap_example.py
python3 history_audit.py
```

Both passed. [The independent checker](history_audit.py) prints the scalar bounds, polarized matrix, both product tables and endpoint data, then reports that all exact checks passed. It does not import the submitted checker. It verifies arithmetic only.

For an optional numerical comparison, use Python 3.13.5 with NumPy 2.5.5, CVXPY 1.10.0 and Clarabel 0.11.1.

```sh
python3 history_audit.py --sdp
```

I compared the three output modes with direct primal programs including a separate output oracle. I also computed $C$ directly from the original values and gradients. On the five schedules in the script every solver status was optimal. The largest absolute discrepancy was below $2\times10^{-8}$. This checks implementation consistency. The mathematical results depend only on the arguments and exact certificate.

The three-step note explains why two different lower examples matter. In the history note, introducing $b$ as an auxiliary distribution over lifted sites, distinct from the actual output weights, would improve motivation. A displayed chain of the two minimax identities would make the quantifiers easier to follow. The affine proof would benefit from displaying the derivative in $q$ and the two orthogonal contributions to the upper bound. These changes address exposition, with no changes to the claimed constants or proof mechanism.
