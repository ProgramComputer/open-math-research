# Real zeros of balanced binary arrays

[Per Alexandersson’s conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) asks whether the enumerator of labeled binary arrays by common column sum has only real zeros for every row count, column count and uniform row cap. His [October 24, 2026 statement](https://github.com/PerAlexandersson/RealRooted/issues/2005) gives the full parameter range and raises the stronger interlacing question for four columns with cap two.

One absolute threshold $N$ gives $\lfloor nr/d\rfloor$ simple negative zeros for every $n\ge N$, $d\ge2$, and $1\le r\le d$. The threshold is ineffective, and the original all-row-count conjecture remains open. **⬜ None** for Lean or Rocq. [Proof and independent reviews](eventual-all/README.md)

For a [two-block extension](block-dichotomy/README.md), divisibility of the special block size by its cap is equivalent to eventual real-rootedness at every fixed height. The extension forbids mixing blocks within a row. **🟩 Full · Lean 4.37.0** for this classification.

Binomial normalization makes column-extension ratios decrease even with arbitrary cell weights, forbidden cells and row-specific intervals. This gives a weighted real-rootedness criterion and identifies the limitation of a proof based on coefficient separation. [Theorem, example and review](weighted-normalization/README.md)

A sharp likelihood bound for one marked row gives a finite real-rootedness criterion for every proper cap greater than one. Two reviewed arguments prove that all 508,000 roots of the fixed million-row instance are simple and negative. Lean checks supporting array-pairing, refinement and overlap lemmas. [Marked-row theorem, proofs and verification](marked-row-likelihood/README.md)

A [finite root-count estimate and five limiting distributions](root-distributions/README.md) locate the moduli of the zeros, including the cap and corank boundaries.

For every row count, $d\ge2$, $4d\ge n$ and $10r\ge9d$ give only simple negative roots. The proof combines an exact finite interval replay with analytic estimates. A separate theorem gives effective cutoffs in other high-cap sectors, including $d\ge4n/\log n$ and $4n(d-r)\le d^2$ for $\log n\ge64$. **⬜ None** for Lean or Rocq. [Proofs and replay](effective-sectors/README.md)

Earlier bounds include the [five-thirds row bound and polynomial cap or corank range](fifth-thirds/README.md), [all fixed quadratic aspects](critical-aspect/README.md), the [absolute quadratic cutoff](quadratic/README.md), [quartic-log cutoff](very-tall/README.md), and [dimension-uniform fixed-cap threshold](fixed-cap/README.md).

There are absolute constants $C>0$ and $N$ such that, for every $n\ge N$, $d\ge Cn/\log n$, and every row cap, the balanced-array polynomial has exactly $\lfloor nr/d\rfloor$ simple negative zeros. The constants are unspecified. This extends the earlier theorem for $d\ge\epsilon n$ with fixed $\epsilon>0$. **⬜ None** for Lean or Rocq. [Theorem, proof and independent review](dense-regime/README.md)

For $2\le d\le n$ and every cap, a reviewed comparison with the unrestricted polynomial leaves at most $CD\sqrt{n\log(n+1)}/d$ of the $D=\lfloor nr/d\rfloor$ roots uncertified as simple and negative. It identifies individual roots below the cap by disjoint disks. The logarithmic and below-cap bounds use unspecified absolute constants. **⬜ None** for Lean or Rocq. [Below-cap comparison](dense-regime/below-cap/README.md)

The rank-dependent theorem gives all simple negative zeros for $d\ge C_\varepsilon\sqrt{nr/\log n}$ when $r\le n^{1/5-\varepsilon}$ or $d\ge n^{3/4+\varepsilon}$, for each fixed $0<\varepsilon<1/5$ and all sufficiently large $n$. The constants are existential. **⬜ None** for Lean or Rocq. [Rank-dependent theorem](dense-regime/rank-dependent/README.md)

A reviewed [sparse-rank curvature bound](sparse-rank-curvature/README.md) gives an explicit sufficient criterion for simple negative zeros with effective rank $r-\sqrt{r\log r}/8$ when $n\ge d\ge2r$ and $\log r\ge32$. **⬜ None** for Lean or Rocq.

For four columns with row cap two, the polynomial has exactly $\lfloor n/2\rfloor$ distinct negative zeros at every row count $n$. The computer-assisted proof covers $0\le n\le532$ by exact finite certificates and $n\ge533$ by a uniform sign argument. Consecutive-row interlacing remains open in this case. **⬜ None** for Lean or Rocq. [Theorem, proof and independent review](four-columns/README.md)

## Strict interlacing when a full row is forbidden

For every $d\ge2$, balanced arrays with row cap $r=d-1$ have $\lfloor n(d-1)/d\rfloor$ simple negative zeros for every row count $n$. Consecutive rows strictly interlace. When the degree stays the same, the new rightmost zero is closer to zero. This settles the entire family $U(d-1,d)$. The general conjecture remains open. [Theorem and proof, pp. 1–4](no-full-row.pdf) · [LaTeX source](no-full-row.tex) · [Proof](no-full-row.md) · [Independent review](review-no-full-row.md) · [Alexandersson’s conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays)

**🟨 Partial · Lean 4.** Lean proves the all-dimension inclusion–exclusion formula directly from the labeled binary matrices. The determinant, spectral argument and strict interlacing have written proofs. The independent referee reviewed the written proof before this Lean theorem was added. A separate exact computation reconstructed 275 rows and checked 242 consecutive nonconstant pairs. [Lean theorem](lean/BalancedNoFullRowCounting.lean) · [Build and axiom audit](lean/README.md#arrays-with-no-full-row) · [Replay](verify_corank_one.py) · [Archive](results/corank-one.jsonl.gz)

[Stable Lean recheck and per-theorem axiom reports](verification.json) · [Reproduce the audit](../../shared/lean/publication/README.md)

The same nested scalar determinant fails for $U(2,4)$ at every nonnegative power of the falling-factorial normalization. [Obstruction at the next cap](scalar-normalization-obstruction.md)

## Eventual interlacing at each fixed rank and dimension

Fix a column count $d\ge2$ and a row cap $1\le r<d$. Let $a_{n,k}$ count labeled $n\times d$ binary arrays with $k$ ones in each column and at most $r$ ones in each row. Define $P_n(q)=\sum_k a_{n,k}q^k$.

**Theorem.** For every fixed pair $(r,d)$ with $1\le r<d$ and all sufficiently large $n$, all $\lfloor nr/d\rfloor$ zeros of $P_n$ are simple and negative. They strictly interlace the zeros of $P_{n+1}$, whose rightmost zero is further right. The proof gives an existential threshold $N(d,r)$. The later [uniform theorem](eventual-all/README.md) removes the parameter dependence for eventual simplicity and negativity. The interlacing threshold here still depends on the fixed pair. [Theorem 1 and proof, pp. 1–10](fixed-rank-eventual.pdf) · [Manuscript source](fixed-rank-eventual.tex)

For three or more columns, the dominant terms in a torus integral come from the two points at which all coordinates have angle $\pi/d$ or all have angle $-\pi/d$. The resulting sign changes locate the central roots. Two limits of the coefficient sequence identify the remaining roots at either end and account for the full degree. The author’s public issue had already described a preliminary eventual argument for $(r,d)=(2,4)$. The manuscript credits this overlap. The project proof has received independent internal review. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) · [Prior four-column claim](https://github.com/PerAlexandersson/RealRooted/issues/2005)

**🟨 Partial · Lean 4.** Lean proves that each connected component of the maximizing set for the balanced-array row polynomial on the fixed-product torus contains a diagonal point. The diagonal phase comparison, integral estimates and final root count have written proofs. [Exact formal scope](lean/README.md) · [Kernel report](verification.json)

For arbitrary hereditary row supports the balanced-array algebra is strongly Koszul. Every specialized ribbon Schur function is a formal multigraded character with nonnegative cell-weight coefficients. A uniform cap gives a nonnegative binomial-basis expansion in the row count. **⬜ None** for Lean or Rocq. [Proof and independent reviews](koszul-ribbons/README.md)

A fixed skew shape has an exact decision procedure for nonnegativity of its quota minor across all array sizes, both at unit weights and coefficientwise. At unit weights, every shape through 18 cells has a nonnegative binomial-basis expansion in the row count. **⬜ None** for Lean or Rocq. [Proof and certificate replay](fixed-shapes/README.md)

## Three columns with row cap two

For every $n\ge0$, the polynomial for $U(2,3)$ has $\lfloor2n/3\rfloor$ distinct negative zeros. Theorem 1 proves the same for the polynomial after one binomial normalization. The [corank-one theorem](no-full-row.pdf) also gives strict consecutive interlacing for the original enumerators. The three-column proof uses explicit sign bounds for $n\ge20$ and exact Sturm counts below that cutoff. One binomial normalization gives an algebraic generating function with four branch points. Estimates for its coefficients at selected phases locate all the zeros, and a finite multiplier transfers the result back to the array polynomial. Agent-assisted independent review checked the argument and ran a separate exact calculation through $n=20$, including the overlap row. [Theorem and proof, pp. 1–7](three-column-all-rows.pdf) · [LaTeX source](three-column-all-rows.tex) · [Proof and review](three-column-all-rows.md) · [Prefix verifier](code/verify_three_column_prefix.py) · [Exact prefix records](results/three_column_prefix.jsonl)

**🟨 Partial · Lean 4.** The three-column module turns strict signs at integer phase levels into an exact count of all $\lfloor2n/3\rfloor$ simple roots of the reflected, once-normalized polynomial. The coefficient formula, analytic estimates, small-row Sturm counts, and multiplier transfer remain at the level of the written proof and exact Python checks. [Formal statement and build instructions](lean/README.md#three-columns-with-row-cap-two) · [Kernel report](verification.json)

## Rebuild the three manuscripts and replay the checks

The December 22, 2026 revisions distinguish the original three-column enumerators from their binomial normalizations and record the later [four-column proof](four-columns/README.md). The earlier open-status remarks on these cases are superseded. Lean coverage is unchanged. The [historical audit](verification.json) reports the original checks and the separate stable recheck.

From this directory with Tectonic 0.17.0, run

~~~sh
tectonic no-full-row.tex
tectonic fixed-rank-eventual.tex
tectonic three-column-all-rows.tex
~~~

For the supplemental corank-one replay and the twenty exact three-column rows, use Python 3.10 or later in a virtual environment here.

~~~sh
python3 -m pip install python-flint==0.9.0
python3 -I -O verify_corank_one.py
python3 -I -O code/verify_three_column_prefix.py | diff -u results/three_column_prefix.jsonl -
~~~

## A sufficient bound valid at every row count

For every $n\ge1$ and every $1\le r\le d$, the normalized sequence $a_{n,k}/\binom nk^d$ is log-concave. It follows that $P_n$ has simple negative roots whenever $d\ge (n+1)\log(2)/2$, or whenever $d\ge\sqrt{nr\log 4}$. The proof applies Kahn and Neiman’s inequality for orientations of multigraphs to pairs of arrays. This conclusion has an independently reviewed written proof. Its orientation argument has no checked Lean or Rocq proof. [Counting argument and full hypotheses](orientation-normalization.md)

## All dimensions through 36 rows

For $0\le n\le36$, the original conjecture holds for every $d$ and $r$. For $d\ge2$ the zeros are simple and negative. At $d=1$ the polynomial is $(1+q)^n$. At row 36, 28 exact residual vectors account for 617 simple negative zeros, verified by Sturm counts, exact dyadic signs and an independent Bézoutian check. This finite result has no checked Lean or Rocq proof. [Row-36 coverage and exact replay](finite-36/README.md) · [Earlier package through 35 rows](finite-residual/README.md)

## All degrees through fourteen

For every row count, dimension and rank, the conjecture holds whenever the polynomial has degree $\lfloor nr/d\rfloor\le14$. For $d\ge2$ its zeros are simple and negative. For $d=1$ the polynomial is $(1+q)^n$. The standalone Python verifier independently reconstructs all 388 polynomials remaining after coefficient separation. This computer-assisted theorem has no checked Lean or Rocq proof. [Proof and reproduction](low-degree.md) · [Finite archive](results/degree_reduction.jsonl)

## Reproduce the published finite range

For $r=2$, $4\le d\le12$, and $0\le n\le40$, the verifier recomputes all 369 coefficient vectors from labeled matchings and again from row capacities. It then counts the real roots by an exact square-free Sturm sequence. Each record contains the full coefficient vector and root count. These finite checks and the asymptotic proof have different scopes. [Archive](results/source_range.jsonl) · [Verifier](verify_source_range.py)

From the repository root, using Python 3.10 or later and a virtual environment, run

~~~sh
python -m pip install python-flint==0.9.0
python -I -O topics/balanced-arrays/verify_source_range.py
~~~

## Every row has a simple negative zero closest to the origin

When $d\ge2$ and $nr\ge d$, the unique closest zero is $-b_n$. In the next row exactly one zero has modulus at most $b_n$, and it satisfies $0<b_{n+1}<b_n$. This applies to every admissible rank at every nonconstant row. The proof counts decompositions into quota-one layers. Lean checks the disk estimate and its geometric bound. The counting argument and the transfer between rows have independent mathematical review. [Proof](first-root.md) · [Formal scope](lean/README.md) · [Exact verifier](verify_first_root.py)

~~~sh
python -I -O topics/balanced-arrays/verify_first_root.py
~~~

## Check the published manuscripts

Use Python 3.10 or later and Tectonic 0.17.0. Run these commands from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/three-column-all-rows.tex
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/no-full-row.tex
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/fixed-rank-eventual.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
