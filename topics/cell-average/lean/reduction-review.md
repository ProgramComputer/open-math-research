# Independent review of the conditional reduction for total degree

Agent-assisted mathematical and Lean source review, 26 December 2026.

**Verdict.** I found no gap in [CellAverage.reduction](Reduction.lean) as a
conditional theorem. Its conclusion includes attainment by a nonzero square.
The required family of rules remains an assumption. This milestone alone
settles no new degree of Conjecture 3.2.

## Comparison with the question

I checked Shumo Cui, Shengrong Ding and Kailiang Wu,
[arXiv:2212.05045v1, §3.7, Conjecture 3.2, printed p. 20](https://arxiv.org/pdf/2212.05045v1#page=20),
including the definitions in §§3.1 and 3.3, (3.20), [Lemma 3.20](https://arxiv.org/pdf/2212.05045v1#page=16)
and [(3.47)](https://arxiv.org/pdf/2212.05045v1#page=17). For the total-degree
space $P^k$, put $n=\lfloor k/2\rfloor$. For each positive $k$ and each
$\theta\in[-1,1]$, the question asks whether minimizing over all polynomials
in $P^k$ nonnegative on the closed square gives the same infimum as minimizing
over squares of elements of $P^n$, with a nonzero square attaining it.

[OriginalOCAD.AtDegree](OriginalOCAD.lean) captures both requirements.
The list representation permits arbitrary real coefficients and repeated
exponents. Every polynomial of the specified degree has a bounded list,
regardless of possible cancellations in other lists. [CompareOCAD.lean](CompareOCAD.lean)
proves representation in both directions for the [table formulation](CellQuestion.lean)
and preserves evaluation and squaring. The condition on a nonzero evaluation
of the root polynomial rules out the zero polynomial even for a list with
cancellations. The admissibility test quantifies over the whole closed square.

The one-dimensional average of a power is zero for odd exponents and
$1/(i+1)$ for even exponents $i$, by direct integration on $[-1,1]$.
The cell mean $A$ uses the product of two such means. The denominator
$B_\theta$ weights the average of the two vertical edge means by $1+\theta$
and that of the horizontal pair by $1-\theta$. This agrees with the source,
including the factor of two in $B_\theta(1)=2$. The comparison with the
source integrals uses this elementary antiderivative calculation. Lean
compares the two exact monomial formulas.

[OriginalOCAD.phi](OriginalOCAD.lean) assigns positive infinity to every
zero denominator, including the zero polynomial. The bridge
`claim_iff` identifies the finite members of both extended sets with
their respective real ratio sets. It establishes a lower bound of zero
and uses an attained finite value in each direction of the equivalence.
Thus neither an empty-set convention for the real infimum nor division
by zero can determine the answer. Independently, the constant square
one gives a finite value of $1/2$ in both sets.

## From even moments to all test polynomials

[OpenReduction](OpenTest.lean) fixes $k$ before requiring `HasRule` at
every $0<u<1$. For each such $u$ the same real number $b$ must work in
the cubature and in the equality $A(q^2)=bB_u(q^2)$ with $q\in P^n$
and $q(1,1)=1$. This normalization is a genuine hypothesis. The proof
does not infer it from the existence of an arbitrary nonzero minimizer.

[The cubature proof](Cubature.lean) averages each node over both coordinate
reflections. A monomial with either exponent odd then vanishes on average,
as does its residual $A-bB_u$. For an even pair $(2i,2j)$ of total degree
at most $2n+1$, one has $i+j\le n$. The assumed triangle of moments
therefore covers both $k=2n$ and $k=2n+1$, including $k=1$. The implication
also allows $k=0$. Nonnegative node weights and membership in the square
give the residual inequality for every admissible polynomial, without
requiring symmetry or a sum of squares representation of the test polynomial.

[Normalized.lean](Normalized.lean) uses saturation to obtain

$$
A(q^2)B_u(p)\le A(p)B_u(q^2)
$$

for every admissible $p$. Multiplication by $B_u(q^2)\ge0$ suffices.
The argument uses no assumption about the sign of $b$.

## Positivity and the limit

* [Riemann.lean](Riemann.lean) bounds the error of the unnormalized
  right-endpoint power sum by one via telescoping. Reflection deals with
  odd powers. [MomentPositive.lean](MomentPositive.lean) extends the bounded
  error to finite linear combinations. A negative mean would force
  unbounded error for nonnegative samples. Applying this once on each
  edge pair and twice for the area gives [nonnegativity](CellTrace.lean)
  even when one directional weight vanishes.
* [AreaDefinite.lean](AreaDefinite.lean) tests the square of
  $q+t x^a y^b$ for arbitrary nonnegative integers $a,b$. If $A(q^2)=0$,
  taking $t=-A(qx^a y^b)$ forces the mixed moment to vanish since
  $A(x^{2a}y^{2b})\le1$. These tests may have higher degree. They use
  unconditional area positivity and require no higher cubature moments.
* In [Row.recover](CauchyRows.lean), two offsets $0<u<v$ eliminate
  the term at index $i$ by replacing the multiplier $a_j$ with
  $a_j(j-i)/(j+u)$. The remaining row still vanishes for every later
  offset, as needed by induction. Reconstruction treats $j=i$ separately,
  so the auxiliary quotient with denominator $j-i$ is never cancelled
  at zero. Repeated indices cause no problem. [ShiftMoments.lean](ShiftMoments.lean)
  applies recovery to the even and odd masks and then in both variables.
  Testing on coordinate indicators forces every coefficient to vanish.
  Thus [mass one implies positive square area](Mass.lean).
* [Swapping coordinates](SwapRule.lean) supplies the negative open
  interval. [Approximation](DenseWeights.lean) includes zero and both
  endpoints. The corner normalization ensures positive coefficient mass.
  Rescaling to unit absolute coefficient sum preserves the displayed
  inequality. [TableCompact.lean](TableCompact.lean) selects indices
  $\sigma(m)\ge m$ simultaneously for finitely many coordinates. Strict
  increase is unnecessary because this bound preserves all tail estimates.
  [Finite sums and products](NearMoments.lean) preserve the limits of the
  mass and the square moments. The same selection works for every fixed
  $p$ in [close_dominates](ClosedRule.lean). Neither the nodes nor their
  number need converge.
* For the limiting $q$, testing the inequality on $p=1$ gives
  $B_\theta(q^2)\ge 2A(q^2)>0$. [Dominates.claim](Dominates.lean)
  can now divide for every finite competitor and exhibits a common least
  value. The argument requires no persistence of the corner normalization
  and constructs no limiting cubature.

## Scope of review

I inspected all 23 Lean source files in this reduction and compared the
statement with the paper. I did not rebuild the sources or replay an
export. The implication concerns $P^k$ only. It proves neither the
tensor-product case nor Conjecture 3.1. To apply it at a new degree, one
must still produce the specified rules for the open positive interval.
