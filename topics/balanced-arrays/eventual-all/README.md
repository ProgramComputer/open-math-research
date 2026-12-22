# Eventual negative zeros for balanced arrays

**Partial theorem.** There is an absolute row threshold $N$ such that, for every $n\ge N$, every $d\ge2$ and every $1\le r\le d$, the balanced-array polynomial has exactly $\lfloor nr/d\rfloor$ simple, strictly negative zeros. The coefficient of $q^k$ counts labeled binary $n\times d$ arrays with common column sum $k$ and every row sum at most $r$. At $d=1$, the polynomial is $(1+q)^n$.

Per Alexandersson’s original conjecture asks for real-rootedness at every row count. The eventual theorem leaves a finite range of possible exceptions, since $d\ge n$ is covered by coefficient separation. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays)

**Status.** An independent, agent-assisted blind referee accepted the written uniform eventual theorem, taking the cited fixed-quadratic and large-dimension theorems as inputs. The row threshold is ineffective, and the verdict leaves the original all-row conjecture open. [Uniform theorem referee report](review.md)

**Fixed-profile review.** An anonymous, agent-assisted independent referee checked the fixed-profile enumeration formula. [Fixed-profile referee report](fixed-profile-review.md) [Editorial follow-up to both reports](editorial.md)

**Formal verification**　🟨 Partial · Lean 4. The research build verifies the exact coefficient support and degree directly from labeled arrays, the one-column identity, and the transfer from an ordered alternating sign sequence to the full multiset of simple negative complex roots. For proper caps it also checks the continuity and endpoint limits of the actual occupied-cell phase, the resulting strictly ordered first-hit radii, and the unconditional quantitative tilt bound using the verified truncated-binomial variance estimates. The analytic signs and the joins between geometric and phase radii needed to construct the complete sign sequence uniformly remain outside Lean. [Checked components, pins and axiom reports](lean/README.md)

## Proof and supporting estimates

- [Main proof](proof.md)

- [Angular signs from the analytic transverse expansion](analytic-angular-signs.md)
- [Fixed-profile global localization](sparse-fixed-profile-global-localization.md)
- [Fixed-profile local integral and constant correction](sparse-fixed-profile-edgeworth.md)
- [Edgeworth transfer for bounded cap ratio](edgeworth-bounded-rank-ratio.md)
- [Finite lower-quota overlap](edgeworth-finite-lower-overlap.md)
- [Sparse-profile transfer in the upper quota band](sublinear-b-generic-upper-transfer.md)
- [Prior results and source screen](literature.md)
- [Manuscript PDF](paper.pdf) and [LaTeX source](paper.tex)

Build from this directory with `tectonic paper.tex`.

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/eventual-all/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
