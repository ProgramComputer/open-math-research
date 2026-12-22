# Eventual real-rootedness of the Eulerian matrix square

Let $A(n,k)$ count permutations of $[n]$ with $k-1$ descents. Mao and Wang conjecture that the row polynomials of the ordinary square $A^2$ have only real nonpositive zeros. [Mao and Wang, Conjecture 4.1, §4, p. 11](https://arxiv.org/pdf/2607.01572v1#page=11)

**Theorem.** For all sufficiently large $n$, row $n$ has a simple zero at zero and $n-1$ distinct negative zeros. The threshold is unknown. This gives a finite gap between the theorem and the all-row conjecture. [Proof and range overlaps](eventual.md) · [Theorem 1 and proof, §§1–6](eventual.pdf#page=1) · [LaTeX source](eventual.tex)

The proof counts zeros inside circles until two families of roots approach each other. On the remaining scales a coefficient expansion gives the local quadratic $\xi^2-\Delta^2-1$, whose two real roots stay separated even when $\Delta=0$. The fixed-disk argument, Cauchy limit for logarithmic root magnitudes, consecutive interlacing in each fixed annulus, and extreme-root laws for every fixed power are in the companion paper. [Counting circles](left-cross-sections.md) · [Collision analysis](theta-lower-bridge.md) · [Companion Theorems 1–3, proofs in §§2–7](paper.pdf#page=1) · [Companion source](paper.tex)

**For every $n\ge3$**, the two smallest and two largest nonzero roots in modulus are simple and negative. At each end they strictly alternate with the corresponding roots of the next row, including separation from its next remaining root. Explicit estimates begin at rows 256 and 40, respectively. Exact checks cover both finite prefixes. These effective endpoint theorems have written proofs and arithmetic certificates. [Theorem 4 and proof, §8](paper.pdf#page=14) · [Smallest roots](nearest-pairs-all-rows.md) · [Largest roots](extreme-pairs-all-rows.md)

**🟨 Partial · Lean 4.** For every matrix power $p$ and cluster index $h\ge1$, Lean verifies the limiting polynomial's coefficient formula and its complete real factorization. The positive root moduli are strictly separated by the factor $(h+1)/h$. The analytic convergence, winding numbers and eventual all-root conclusion have independently reviewed written proofs. [Lean source and checks](lean/README.md)

[Stable Lean recheck and per-theorem axiom reports](verification.json) · [Reproduce the audit](../../shared/lean/publication/README.md)

## External reports as of 22 December 2026

Qihang Xie claims the Eulerian result for every row in [Theorem 1.7, aiXiv:2612.03519v2, p. 4](https://aixiv.online/pdf/2612.03519v2#page=4). Its status here is **external proof reported, independent check pending**. Sarvesh Kapre [reports a gap at row 352, Proposition 2, p. 3](https://sarveshkapre.com/papers/eulerian-matrix-square/eulerian-matrix-square-v1.0.0.pdf#page=3) in the midpoint requirement of [Xie’s Lemma 8.1(2), p. 17](https://aixiv.online/pdf/2612.03519v2#page=17). The objection concerns the proof. Kapre’s [Theorem 1](https://sarveshkapre.com/papers/eulerian-matrix-square/eulerian-matrix-square-v1.0.0.pdf#page=1) reports strict interlacing through row 1024 after dividing by the common factor. Neither external report enters the repository proofs or the verified ranges below.

## Build the manuscripts

From this folder run

~~~sh
tectonic --keep-logs paper.tex
tectonic --keep-logs eventual.tex
~~~

## Exact computations

All rows $0\le n\le256$ passed exact real-rootedness tests. So did the selected larger rows $384,512,768,1024$. For the extended range an independent verifier reconstructs every coefficient from the alternating Eulerian formula and checks the polynomial's signs at rational separators. At $n=1024$ the signs account for every one of the 1,023 nonzero roots. [Rows 0–125](results/family-rows.jsonl) · [Rows 126–255](results/rows-126-255.jsonl.gz) · [Seven larger certificates including 256 and 1024](results/large-rows.jsonl.gz) · [Independent verifier](verify.py)

From the repository root, with Python 3.10 or later and python-flint 0.9.0, run

~~~sh
python -I -O topics/eulerian-matrix-square/verify.py --initial
python -I -O topics/eulerian-matrix-square/verify.py
python -I -O topics/eulerian-matrix-square/verify.py --interval 126 255 --archive topics/eulerian-matrix-square/results/rows-126-255.jsonl.gz
python -I -O topics/eulerian-matrix-square/code/nearest_pair_bounds.py
python -I -O topics/eulerian-matrix-square/code/nearest_pair_prefix.py --replay
python -I -O topics/eulerian-matrix-square/code/extreme_pair_all_rows.py topics/eulerian-matrix-square/results/extreme-pairs.jsonl --replay
~~~

## Check the published manuscripts

[Eventual theorem (PDF)](eventual.pdf) · [LaTeX source](eventual.tex)

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run these commands from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/eulerian-matrix-square/eventual.tex
python3 -B shared/manuscripts/check.py --build topics/eulerian-matrix-square/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
