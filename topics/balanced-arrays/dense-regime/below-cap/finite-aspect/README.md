# Simple negative roots above quarter dimension

Let $P$ count labeled $n\times d$ binary matrices by their common column sum, with every row sum at most $r$. For $n\ge10^6$ and $d\ge n/4$, all but at most

$$
\left\lceil n\sqrt{\frac{\log(100n)}{2d}}\right\rceil+4
$$

of the $\lfloor nr/d\rfloor$ roots are proved simple and negative. At more than half as many columns as rows, coefficient separation gives the full degree of simple negative roots. The bound holds for every cap $1\le r\le d$. Each certified negative root lies in an annulus containing exactly one zero counted with multiplicity. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) · [Manuscript](paper.pdf) · [LaTeX source](paper.tex)

For **one million rows, 250,000 columns and cap 127,000**, the polynomial has degree 508,000. Theorem 1 guarantees at least **501,926 simple negative roots**. The [complete proof](marked-row/complete-instance/README.md) now accounts for all 508,000. Exactly **500,000** lie strictly inside the unit disk and exactly **333,333** lie strictly inside the disk of radius $2^{-250000}$. All roots in both disks are simple and negative, and both boundaries are free of roots. The second disk uses a separate interval calculation at the exact tilt $1/2$. A sharper binomial-tail check and a row-switching argument together isolate 502,482 simple negative roots, leaving 5,518 between the certified ranges. [Outer-root proof and exact counts](upper-edge/README.md) [Exact integer interval checker](verify.py) · [Earlier finite bounds on disk counts](../../../root-distributions/README.md)

At each covered central quota, seven consecutive unrestricted terms control the entire comparison circle. The cap changes those terms little enough that the rotated polynomial stays in the right half-plane. Near either endpoint a single term supplies the winding number. A separate angular argument covers $3\le n/d\le4$, $1/4\le k/n\le3/4$, $1\le r<d$, $n\ge10^6$ and expected overflow $\eta=n\Pr(\mathrm{Bin}(d,(k+3)/n)>r)\le10^{-6}$. It gives the same count throughout the tilt bracket. [Independent root-count review](review.md) · [Angular radius proof and replay](angular-review.md) · [Angular arithmetic checks](verify-angular.py)

**Formal verification**　⬜ None. Two independent agents reviewed the finite comparisons. Use Python 3 with assertions enabled from this directory. The first checker prints the two disk counts and the 501,926-root guarantee. The second reports 27 rational checks.

~~~sh
python3 -IB verify.py
python3 -IB verify-angular.py
tectonic paper.tex
~~~

The [uniform eventual theorem](../../../eventual-all/README.md) gives no numerical height threshold. The all-height real-rootedness conjecture remains open. The earlier below-cap comparison supplies an absolute-constant estimate on a broader range of dimensions. The theorem here gives an explicit error and height for every dimension at least one quarter of the height. The original tail comparison leaves a transition where the expected number of overflowing rows grows. [Earlier comparison](../proof.md) · [Source and prior-work checks](../../../root-distributions/literature.md)

The [marked-row comparison](marked-row/README.md) and [mixed-phase estimates](marked-row/mixed-phase/README.md) certify the first 506,470 roots and row switching certifies the last 95. The centered and phase-order estimates certify the intervening 1,435 roots, so all 508,000 roots of this fixed instance are simple and negative. [Proof and independent review of the complete instance](marked-row/complete-instance/README.md)

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/dense-regime/below-cap/finite-aspect/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
