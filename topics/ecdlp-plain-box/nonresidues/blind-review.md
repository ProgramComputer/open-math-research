# Independent agent review of the short-interval packet

I wrote [the independent specification](lean/ShortReference.lean) from `claim.md` before reading the proposed argument or Lean proof. The reference defines the affine equation, full discriminant, finite sets of admissible integer abscissas and nonsquares, and the least bound for all three absolute factors under the stated root placement.

## Mathematical judgment

All three partial claims are correct. Take $r=\lfloor X/2\rfloor$ and $s=X+1-r$. Then $0\le r<s$, $r+s=X+1$, and $X+s=M$. The three root differences are $s-r$, $2r+s$, and $r+2s=M+1$. Thus when $M+1<p$, the roots are distinct modulo $p$. The product polynomial has vanishing quadratic coefficient and the coefficients of a short Weierstrass cubic are $rs-(r+s)^2$ and $-rs(r+s)$. For $1\le x\le X$, its value is the negative of the product of the three positive factors $x+r$, $x+s$, and $r+s-x$. Each is at most $M$ and nonzero modulo $p$. If each were a square then that value would be a nonsquare because $p\equiv3\pmod4$. Hence an admissible abscissa forces a nonsquare factor. Each factor function is injective on the abscissa interval, so the union of its three inverse images has size at most three times the number of nonsquares. As $X\le M<p$ in this case, the natural integer indices represent distinct field abscissas. When $p\le M+1$, $p-1\in[1,M]$ already supplies a nonsquare for the first conclusion.

For any allowed integer placement, $s\ge r+1$ and $r+s\ge X+1$, so $2s\ge X+2$. At $x=X$, the unsigned factor $X+s$ is at least $M$. The proposed placement bounds all three factors by $M$ and attains $M$ at $x=X$. Thus the paper argument proves attainment and optimality for exactly the stated placement class. It gives no optimality over other root placements or over other nonsingular models.

## Comparison with the original Lean packet

- `ShortInterval.necessary_all` gives the first claim for every stated prime and positive $X$, including the $p\le M+1$ case. The `Fact p.Prime` instance is the same prime hypothesis. Its discriminant predicate omits the factor $-16$, which is nonzero at all these primes, and `IsSquare` is equivalent to the square equation in the reference. The natural interval membership and finite-set nonemptiness presentations are equivalent.
- `ShortInterval.density` gives the second claim under exactly $M+1<p$. Its filtered finite set counts a successful abscissa once even if the cubic has two square roots. The three finite images used to bound it need only contain the corresponding abscissas. Possible extra values caused by truncated natural subtraction cause no problem for the inequality.
- `ShortInterval.best_threshold` gives the lower-bound direction for the optimal placement in natural-number parameters. The signed-root hypotheses imply $0\le r<s$ and $X<r+s$, so the parameter types cover the intended placements. The other two theorems use the attaining construction internally. The original file exports neither a separate attainment statement about all three unsigned factors nor the `IsLeast` specification. Advertise this as partial formal coverage of the third conclusion when referring to [the submitted proof](lean/ShortInterval.lean) alone.

## Comparison with the source problem

The pinned primary source asks whether the plain box on the given model, $u=1$, has coverage bounded below. Theorem 3, printed p. 5, uses $X=\lfloor p^{1/m}\rfloor$ and coverage by generic $m$-term decompositions with abscissas in $[1,X]$. The quantitative objective is a positive fraction of targets on every given model for fixed $m\ge2$ and large prime fields. Section 5 supplies the context for the coverage fraction, and Theorem 3 varies the isomorphic model. [Kaarel Kaarelson, *A Fast Algorithm for Elliptic-Curve Discrete Logarithms*, v2, November 1, 2026, §11 Problem 1, printed p. 56](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56).

The first conclusion is a necessary condition for the preliminary uniform nonemptiness step on a restricted prime class. It gives no sufficiency for nonemptiness. The second is an upper bound for one particular model. Neither proves nor disproves a uniform positive fraction of decomposable targets, and the Lean file has no group-law or decomposition formulation. The original open question remains open. The model constructed from $r,s$ also gives no bound on the number of small abscissas of a particular prescribed model such as secp256k1.

## Replay

I compiled both files successfully with `/bin/bash /tmp/newproof10/src/compile.sh Reference Proof` (run as separate targets) in the packet directory, using native Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The script uses cached dependency libraries. This was a native Lean kernel replay. The printed axiom lists were as follows.

| Declaration | Axioms |
| --- | --- |
| `ShortInterval.necessary_all` | `propext`, `Classical.choice`, `Quot.sound` |
| `ShortInterval.density` | `propext`, `Classical.choice`, `Quot.sound` |
| `ShortInterval.best_threshold` | `propext`, `Quot.sound` |

The primary source PDF was retrieved from its pinned GitHub commit and checked using PDFKit text extraction.
