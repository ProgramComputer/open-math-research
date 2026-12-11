# A short-interval condition for uniform elliptic-curve coverage

Let $p$ be a prime congruent to three modulo four and $X\ge1$ an integer. Write $M=\lfloor(3X+3)/2\rfloor$. If every nonsingular short Weierstrass model over $\mathbb F_p$ has an affine point with abscissa in $[1,X]$, there is a positive quadratic nonresidue at most $M$.

There is also a counting version. If $p>M+1$, one nonsingular model has at most three times as many admissible abscissas as there are quadratic nonresidues in $[1,M]$.

**Scope.** This is a necessary condition in the prescribed-model coverage question. The chosen model varies with the interval. Uniform positive coverage and the number of representable targets on secp256k1 remain open here. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/467) · [Original question, Kaarelson v2, §11 problem 1, p. 56](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56)

## Proof

Choose $r=\lfloor X/2\rfloor$ and $s=X+1-r$. The three distinct integer roots $-s,-r,r+s$ have sum zero. Their greatest separation is $M+1$, so the cubic they define is nonsingular modulo $p$ when $M+1<p$. For $1\le x\le X$ its value is

$$
-(x+r)(x+s)(r+s-x).
$$

All three unsigned factors belong to $[1,M]$. Since $-1$ is a nonsquare, any affine point requires at least one of these factors to be a nonsquare. Each of the three maps from $x$ to an unsigned factor is injective. Taking the union of the three preimages proves the counting bound. If $M+1\ge p$, the nonresidue $p-1$ already lies in the interval for the first assertion.

For any other root placement $-s<-r\le0$ and $r+s>X$ of this form, $X+s\ge M$. Thus $M$ is sharp for the certificate that bounds each of the three factors by the same integer. A model with few points in a given finite field does not settle the asymptotic coverage conjecture.

At fixed $m$, positive coverage requires at least a constant times $p^{1/m}$ admissible points, since $F$ inputs give at most $F^m$ ordered sums. Each admissible abscissa lifts to at most two points. Consequently the proposed coverage bound would force a positive density of nonresidues in the indicated interval on this progression. The least-nonresidue condition by itself is compatible with the Dirichlet GRH bound and supplies no infinite family of exceptions at fixed $m$. [Lamzouri, Li and Soundararajan, Corollary 1.1](https://doi.org/10.1090/S0025-5718-2015-02925-1) · [Sutherland’s published verification record](https://math.mit.edu/~drew/shortgrh/)

## Verification

[Lean statements and proof](lean/ShortInterval.lean) · [Build instructions and scope](verification.md) · [Independent arithmetic review of the nonemptiness condition](arithmetic-review.md)
