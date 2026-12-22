# Zeros of ordered partitions counted by large blocks

**External proof reported, independent check pending.** [Chengyi Fang, v1.0.0, Chapter 2, Theorem 1, p. 5](https://doi.org/10.5281/zenodo.25117011) reports all thresholds and sizes. At shape one the weight of a partition with $b$ blocks is $b!$, counting all block orders. Shift one gives the consecutive pair. [Issue #1](https://github.com/ProgramComputer/open-math-research/issues/1) tracks the review. The following statements describe the repository’s own results.

Give an ordered set partition of $[n]$ weight $t^k$ when exactly $k$ blocks have size at least $j$. Write $O_{n,j}(t)$ for the sum.

**Theorem.** For each fixed $j\ge2$, every sufficiently large row has only simple negative zeros and strictly interlaces its successor. The distribution of the zero moduli has an explicit limit with uniform error $O_j(1/n)$. For $j=2,3,4$, strict interlacing holds in every size. The general proof leaves the cutoff dependent on $j$ and undetermined. [Original conjecture](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L421-L429)

**Uniform eventual theorem.** One old-size cutoff works for every threshold and every root rank. Above it, each row has simple negative zeros and the consecutive rows strictly interlace. The cutoff is existential. Formal verification is ⬜ None. [Proof, independent reviews and checks](uniform-eventual/README.md)

**Low-degree theorem.** For every threshold $j\ge2$, consecutive rows strictly interlace for old sizes $j\le n\le3j-1$. Their roots are simple and negative. This includes both degree increases through the first cubic row. Formal verification is ⬜ None. [Linear-old proof](first-degree-increase/README.md) · [Quadratic-old proof](quadratic-rows/README.md) · [Independent review and exact checks](quadratic-rows/review.md)


At every size, ordered partitions satisfy a fractional Newton inequality with top parameter $n/j$, and their tilted large-block counts admit a coupling with jumps at least $j$ positions apart. The Newton inequality has the exact polynomial degree whenever $j$ divides $n$. [Coefficient theorem, proof and checks](likelihood-ratio/README.md)

Every consecutive pair with cubic or quartic old row strictly interlaces. Together with the earlier low-degree theorem this covers every old size $n<5j$ at all thresholds. [Uniform certificates and independent review](bounded-degree/README.md)

An explicit range allows the old degree to grow with the block threshold. The written bound and the rational constructor both give an explicit cutoff for each old degree. [Growing-degree theorem and checks](effective-degree/README.md)

| Threshold | Proof and verification |
|---|---|
| Two | [Proof](threshold-two.md) · [Manuscript](paper.pdf) · [Source](paper.tex) |
| Three | [Proof and finite prefix](threshold-three.md) · [Manuscript](threshold-three.pdf) · [Source](threshold-three.tex) |
| Four | [All-size proof](threshold-four-effective.md) · [Pole classification](threshold-four-eventual.md) · [Manuscript](threshold-four.pdf) · [Source](threshold-four.tex) |
| Every fixed $j\ge2$ | [Eventual strict interlacing and distribution](all-fixed-thresholds.md) · [Proof of the outer root count](fixed-threshold-outer-interface.md) · [Manuscript](all-fixed-thresholds.pdf) · [Source](all-fixed-thresholds.tex) |
| Edges at every threshold | [Sharp zero-free interval for every row](lower-spectral-edge.md) · [Strict interlacing for an initial positive fraction in sufficiently large rows](fixed-threshold-inner-zeros.md) · [Outermost complex zeros and their scales](fixed-threshold-outer-zeros.md) |

A single eventual old-size cutoff works for any fixed number of available outer ranks, uniformly over every block threshold. These roots are simple and negative, with strict consecutive order. Formal verification of this partial theorem is ⬜ None. [Proof and independent replays](outer-ranks/README.md)

The written proof for arbitrary fixed thresholds uses a dominant conjugate pole pair. Two independent exact calculations verify all 27 polynomial inequalities needed for thresholds four through twelve. The smallest rational lower bound is $29/150$. [Bernstein certificate](results/angular-modulus.json) · [Independent verifier](code/check_angular_separation_independent.py)

For every threshold, rescaling about the sharp lower edge gives a sinc limit. Its derivatives identify the first real zeros of every fixed derivative through Bessel zeros. These general edge results have independently reviewed written arguments. [Sharp-edge manuscript](sharp-edge.pdf) · [Source](sharp-edge.tex)

At threshold two, the moduli of the zeros have an explicit limiting distribution. The smallest approach a positive limit on the $n^{-2}$ scale. The largest grow on the $n^2$ scale, with different constants in odd and even rows. [Threshold-two distribution](root-law.md) · [Threshold-three distribution and lower edge](threshold-three-root-law.md)

**🟨 Partial · Lean 4.** Lean derives the complete negative root multiset and strict order from alternating signs at the previous row’s zeros, for both possible degree changes. Lean also reduces the upper complex pole equation to a real phase equation, proves at most one pole in each permitted band, and verifies the sign shift from two residue error bounds. For threshold three, Lean verifies the quantitative pole separation, cancellation of the real residue, transfer of signs, and the floor-degree root count under their stated hypotheses. At arbitrary thresholds $j\ge4$, Lean checks the sine-weight inequality on the sector boundary, its implication for the complex numerator, and an angular derivative sign under explicit coefficient bounds. For threshold four, Lean proves the four-pole determinant identity, the margin after perturbation, and the transfer of signs under the analytic error bounds. The analytic residue estimates and the connection to the counting generating function have written proofs. [Root theorem](lean/OrderedThresholdTwoSigns.lean) · [Pole and sign theorems](lean/OrderedThresholdTwoPhase.lean) · [Three-pole theorems](lean/OrderedThresholdThreeSigns.lean) · [Angular inequalities](lean/OrderedGlobalAngular.lean) · [Four-pole sign transfer](lean/OrderedThresholdFourSigns.lean) · [Kernel report](verification.json)

[Stable Lean recheck and per-theorem axiom reports](verification.json) · [Reproduce the audit](../../shared/lean/publication/README.md)

Two coefficient recurrences agree for $0\le n\le104$. Exact Sturm counts verify all 105 rows and exact signed remainders verify all 104 consecutive pairs. A further 24 certified interval comparisons test the principal-residue estimate. [Coefficient vectors and root counts](results/threshold-two.json.gz) · [Verifier](code/threshold_two_check.py)

At threshold three, a standard-library verifier independently reconstructs 97 complete coefficient vectors, root counts, and 96 consecutive signed remainder chains. These overlap the analytic proof from row 94. Two exact methods also compare the outermost three coefficients for 105 rows at thresholds two through eight. [Three-block finite archive](results/threshold-three.json.gz) · [Outer coefficient ratios](results/outer-coefficients.json)

At threshold four, the analytic real-rootedness argument applies for $n\ge119$, and the consecutive interlacing argument applies for $n\ge199$. Three counting methods agree on all 5,151 coefficients through row 200. Independent Sturm and Sturm–Tarski calculations cover 201 rows and 200 consecutive pairs. Two certified interval computations exclude crossings of a pole boundary. [Complete exact archive](results/threshold-four-independent.jsonl.gz) · [Primary verifier](code/threshold_four_effective.py) · [Independent verifier](code/threshold_four_independent.py)

From the repository root, with Python 3.10 or later, run

~~~sh
python -m pip install python-flint==0.9.0
python -I -O topics/ordered-large-blocks/code/threshold_two_check.py
python -I -O topics/ordered-large-blocks/code/threshold_three_check.py
python -I -O topics/ordered-large-blocks/code/threshold_three_replay.py
python -I -O topics/ordered-large-blocks/code/verify_lower_spectral_edge.py
python -I -O topics/ordered-large-blocks/code/outer_coefficient_check.py
python -I -O topics/ordered-large-blocks/code/verify_angular_modulus.py
python -I -O topics/ordered-large-blocks/code/check_angular_separation_independent.py
python -I -O topics/ordered-large-blocks/code/threshold_four_effective.py
python -I -O topics/ordered-large-blocks/code/threshold_four_independent.py topics/ordered-large-blocks/results/threshold-four-independent.jsonl.gz --verify
~~~

In the [shared Lean project](../../shared/lean/README.md), run `lake build OrderedThresholdTwoSigns OrderedThresholdTwoPhase OrderedThresholdThreeSigns OrderedGlobalAngular OrderedThresholdFourSigns`.

## Check the published manuscripts

Use Python 3.10 or later and Tectonic 0.17.0. Run these commands from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ordered-large-blocks/all-fixed-thresholds.tex
python3 -B shared/manuscripts/check.py --build topics/ordered-large-blocks/paper.tex
python3 -B shared/manuscripts/check.py --build topics/ordered-large-blocks/sharp-edge.tex
python3 -B shared/manuscripts/check.py --build topics/ordered-large-blocks/threshold-four.tex
python3 -B shared/manuscripts/check.py --build topics/ordered-large-blocks/threshold-three.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
