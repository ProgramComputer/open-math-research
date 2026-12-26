# Blind review of the three-step objective-gap counterexample

26 December 2026. Independent, agent-assisted blind review. I received an anonymized manuscript, the source statements and verification materials. I recorded the mathematical judgment and exposition review below before opening the formal sources.

## Judgment on the mathematics

**Pass.** The argument disproves the objective-gap part of [Conjecture 1, §15, p. 19, 20 December 2026](https://doi.org/10.5281/zenodo.25459872) with exactly the scores and quantifiers in §2, p. 4. I found no substantive gap. It proves a strict penalty for every nonterminal fixed convex combination, even though the actual terminal worst-case score exceeds the benchmark. This suffices for the unrestricted-dimension statement. The fixed-dimensional extension for each $d\ge3$ and the open sets of schedules at each length $N\ge3$ also follow on paper.

The general question quantifies over positive steps, with no upper bound of two. It allows $L=R=1$. The decision variable is a single vector of weights chosen before the instance. The supremum of the objective gap at the resulting point ranges over all admissible differentiable convex functions with $1$-Lipschitz gradient, minimizers, initial points of distance at most one, and all positive finite dimensions. The normalized score is twice this supremum. At the schedule $(14/9,24/11,12/11)$ we have $s=478/99$, $H=99/1055$, and the proof gives

$$
W_\infty(e_3)\ge 2\frac{1173}{25000}>H,\qquad
W_\infty(\sigma)\ge W_\infty(e_3)+\frac{80}{20093741}(1-\sigma_3).
$$

The weight vector $e_3$ belongs to the simplex. All other vectors there have $1-\sigma_3>0$. Thus the left side of the conjectured equivalence fails while the right side holds. The proof does not need the value of the supremum or its attainment.

## Source comparison

- The cited source's Theorem 1, p. 5, reports the one- and two-step results. Section 15 presents numerical three-step evidence. I checked the scope of these statements. Neither result is a premise here.
- [Luner and Grimmer, arXiv:2402.12493v4](https://arxiv.org/pdf/2402.12493v4#page=12), Lemma 3.1, (C1) and Theorem 3.1, pp. 8–11, give the benchmark example and the equality case. Section 3.2.1 on p. 12 discusses the converse. Their displayed Conjecture 3.3 asks for strict improvement over the benchmark itself. The manuscript correctly distinguishes that stronger request. The clipped derivative remains constant along the full run since even the proposed final position $1-sa=(1+s)a$ exceeds $a=1/(1+2s)$.
- [Fithian, Niazadeh and Nuti, 3 June 2026, Appendix C, p. 37](https://pranavnuti.com/Solving_Open_Problems_in_Operations_Research_using_AI.pdf#page=37), Corollary 1 and Remark 1, distinguish the benchmark counterexample at $h=7/4$ from improvement relative to the actual last iterate. The citation is accurate.
- [Taylor, Hendrickx and Glineur, arXiv:1502.05666v6, Theorem 4, p. 10](https://arxiv.org/pdf/1502.05666v6#page=10) specializes at $\mu=0,L=1$ to exactly the ordered inequalities in Lemma 3. The manuscript includes a self-contained proof.

## Independent checks

1. **Comparison with the actual supremum.** Translation of the minimizer commutes with the gradient updates and with the output because the weights sum to one. The bound $\Vert x_i\Vert \le\prod_{t<i}(1+h_t)$ and the quadratic upper bound on the gap ensure finiteness uniformly in dimension. Restriction to terminal gaps $Y\ge P$ preserves the supremum because one such instance attains $P$. This handles both possible cases $U=P$ and $U>P$. On that restricted set, every directional inner product is bounded below by $(P-C)/\max_k\gamma_k$ at once. The supporting plane controls the function at the average itself. There is no interchange of optimization over instances with optimization over weights.
2. **Global realization.** Subtracting the tangent slope and taking a unit gradient step gives the necessary inequalities. For sufficiency, the minimum in the slope formula is a common negative quadratic plus a concave function. It is coercive downwards and has a unique maximum. The two strong-concavity inequalities give the stated Lipschitz estimate. The error between the affine support and the value at a nearby point is bounded by the squared distance, proving differentiability. At $x_i$ it is $S_{ji}$ that bounds every term evaluated at $g_i$ from below by $v_i$. The term at $i$ realizes equality. The site with zero gradient supplies an actual minimizer. These checks exclude an obstruction from nonrealizable finite data.
3. **Lower certificate.** I read the integer tables directly from the TeX source and recomputed the 20 ordered slacks, comparing the inputs separately with the JSON. For $D=10^7$ the scaled positions $99D x_i$ for $i=1,2,3$ are $(720439016,-395006612,0)$, $(602301488,-112987292,-173352960)$ and $(491641124,-137908940,-137687364)$. The row minima in units of $1/(198D^2)$ are $6873269634,7501625442,7891132078,3201115581,4128567300$ at columns $1,2,0,2,0$. In particular all off-diagonal slacks are positive. The gap $P=1173/25000$ exceeds $C=H/2=99/2110$ by $3/5275000$.
4. **Upper certificates.** In each column the integer net outflows are $(0,0,0,-D,D)$. The slack sum therefore equals $-Y-\sum\lambda_{ij}Q_{ij}$, confirming the plus sign on $Q$ in the remainder. I checked positive definiteness by evaluating the scalar form on unit vectors and sums, polarizing, and computing the leading principal determinants by permutation expansion. Specifically, for $b=2110\cdot198D$ use the integer matrix $B_{ij}=b(q(u_i+u_j)-q(u_i)-q(u_j))=2bM_{ij}$. If $d_r$ is its leading determinant of order $r$ and $d_0=1$, all fifteen $d_r$ for $1\le r\le5$ are positive. The floors of $10^8d_{r+1}/(2b d_r)$ reproduce all three rows below. This calculation uses determinants independently of elimination.

| Direction | First | Second | Third | Fourth | Fifth |
|---|---:|---:|---:|---:|---:|
| 0 | 4691943 | 331875 | 24680 | 534995 | 15363 |
| 1 | 4691943 | 283249 | 84 | 1440 | 40 |
| 2 | 4691943 | 1336807 | 1282546 | 2447185 | 502334 |

Summing over coordinates imposes no dimension restriction on the upper certificates. The unnormalized penalty is $40/20093741$. I also ran `python3 -B verify.py`. It reported 20 ordered pairs, minimum slack $355679509/2200000000000000$, and five positive pivots in every direction. The JSON and manuscript integers agree.

5. **Extensions.** Ignoring extra coordinates preserves convexity and the Lipschitz bound, giving the same witness for each $d\ge3$. For the nearby triples one may keep $C$ fixed. Positivity of the finitely many strict slacks and leading minors persists, and the benchmark in gap units is continuous. The short prefix stays in the ball by adding the two interpolation inequalities against the minimizer. Its displacement and the displacement of every prefix point from its endpoint are at most $T$. The suffix has Lipschitz constant at most $4^3$ and fixes zero, giving gap loss at most $4096T$. At $T=10^{-11}$ the margin $P-C-4096T-5\cdot10^{-7}$ equals $36609/1318750000000>0$. The smallest guaranteed excess of a prefix derivative over $10^{-6}$ from the displayed bound at that endpoint is $669137989/892790625000000>0$. Thus no overlooked prefix weight can invalidate the comparison. The conditions describe a nonempty open set for each length, including the empty prefix at length three.
6. **Limits.** The example uses a step above two. It gives no conclusion for the dimension-free gradient norm, fixed dimensions one and two, schedules capped at two, or adaptive output rules. I did not reproduce the heuristic search near $1.0924$. No step of the proof depends on it.

## Exposition and reproducibility

**Pass.** The motivation distinguishes a large example from a worst-case comparison before the certificates appear. The three constrained directions, the flow explanation, the sample entry of the scalar matrix and the prefix estimates give a clear route through the main calculations. The symbols for the threshold, witness and actual supremum stay distinct. I found no hidden inference requiring substantial reconstruction or needless technical machinery. The seven rendered pages are legible, including the integer tables, subscripts and cross-references. The proof is reproducible from the printed data.

Three optional refinements would help readers. In the benchmark paragraph first write the candidate trajectory $x_i=1-a\sum_{j<i}h_j$ and note by induction that it stays above $a$. In the verification paragraph give the checker's stated Python 3.10+ prerequisite, expected count of 20 slacks and five positive pivots per direction. The title could specify “worst-case gap” to keep the minimax scope visible even without the abstract.

## Lean statement and coverage

**Pass on correspondence, by inspection.** After the preceding review I read all 16 supplied Lean source files. In `GQuestion.lean`, `Average.Conjecture` quantifies over every positive length, positive $L,R$ and positive schedule. `Gaps` ranges over every positive finite dimension and all instances. It takes the objective at the fixed output, subtracts the value at a genuine global minimizer, and normalizes by $2/(LR^2)$ inside the supremum. That positive factor commutes with the supremum. The iteration, squared radius constraint, simplex, choice of last point, order of infimum and supremum, benchmark and two strict inequalities match the source.

The coordinate form of smooth convexity is faithful. `V d` consists of $d$ real coordinates, with Euclidean dot product and squared length. `SmoothConvex` requires an everywhere supporting slope $G$ and a squared Euclidean Lipschitz inequality. For $L>0$ these imply

$$
0\le f(y)-f(x)-\langle G(x),y-x\rangle
\le\langle G(y)-G(x),y-x\rangle\le L\lVert y-x\rVert^2.
$$

Hence $G$ is the derivative vector, and the supremum of its supporting affine functions equals $f$, so $f$ is convex. Conversely a differentiable convex function with $L$-Lipschitz gradient satisfies the two requirements. `GModel.lean` also proves a quantitative first-order remainder for the unit model. The development uses this coordinate specification throughout. No translation to a separate calculus API is required for this statement.

- `GExtend.lean` constructs a global interpolant by feasible levels and maximizing slopes. `GLower.lean` checks the integer data and uses that extension to exhibit an attainable normalized endpoint gap in dimension three.
- The three `GDir` modules prove the directional inequalities as sums of weighted slacks and weighted squared lengths. I independently parsed their weights and squares. For each direction the flow agrees with the supplied table and the five weighted squares sum to $10^7q_k$ on all fifteen vectors $u_i+u_j$ with $i\le j$, enough to identify the forms.
- `GBounds.lean` gives a finite upper bound at the schedule for every admissible weight. `GMargins.lean` obtains the uniform penalty for any qualifying trajectory. In `GResolution.lean`, `Average.separation` compares to the actual supremum and `Average.endpoint_optimal` proves equality of the infimum with the last score. The proof handles nonemptiness and boundedness where the conditional real extrema are used. `Average.exceeds` establishes the strict comparison with the benchmark. `Average.resolution` concludes `Average.Disproof`, defined in `GTarget.lean` as the negation of the separately stated conjecture. The strict uniqueness assertion follows immediately from separation and the simplex identity, although there is no separately named uniqueness theorem.

I found no gap between the source target and the apparent formal scope. The fixed-dimension statement and the open-set extension are correctly identified as paper results. I saw no placeholder proofs or newly postulated axioms. This was a source review. I did not run Lean, observe the output of the axiom command, or replay an export in an independent kernel. Those build and verification checks require a separate record.
