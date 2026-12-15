# Blind review of the two-block theorem

**Verdict.** The proposed proof establishes the full two-block theorem and supplies no resolution of [Per Alexandersson’s uniform-matroid conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) as stated in [issue #2005](https://github.com/PerAlexandersson/RealRooted/issues/2005). I found no mathematical gap in the two-block argument.

## Scope and argument

The original row can use any subset of at most $r$ among $d$ columns. Here the $L\ge1$ additional columns must also have quota $k$. A row using them can use any number of them and no special columns. In the nondivisible case $r\ge2$, a singleton ordinary support cannot be augmented by either element of a legal special pair. This violates matroid augmentation. At $L=0$ the array count recovers the original model, but the original degree is $\lfloor nr/d\rfloor$. The theorem and its degree cutoff require $L\ge1$.

I checked the capacity bound and its attainment. Cycling the $dk$ entries uses distinct rows within each column and at most $r$ visits per row. Independent ordinary columns then give the claimed bounds and support $0\le k\le m=\lfloor nr/(d+r)\rfloor$, including $n=0$. The multiplicative counting loss is independent of $L$.

For $r\mid d$, each outward step in the two upper binomial arguments decreases or preserves the product. Strictness already holds in the common binomial row. Raising the bases to the $L$-th power gives any fixed multiplier simultaneously at all internal indices for each fixed $n$. The factor $16$ gives a bound of $1/3$ of the central term on each tail. The alternating signs yield $m$ distinct negative roots and hence simplicity.

For $r\nmid d$, the drop in the ceiling increments is forced by $c_r=d\lt r c_1$. The two outer slack exponents together exceed twice the middle one by at least one. The factorial bound therefore suffices. In the simultaneous construction $d+r\le b\lt (H+1)(d+r)$, so a single height threshold works for every residue. The $H$ centers are internal, spaced $r$ apart and fixed before choosing the multiplier or width. The linear-factor induction preserves all the stated coefficient inequalities, including at the zero boundary. One strict reversal rules out real splitting and implies a nonreal conjugate pair. This argument gives no count of pairs beyond one.

## Independent exact check

I reconstructed $(n,d,r,L)=(100,3,2,30)$ by taking the first two special columns to overlap in $j$ rows. The third column must avoid their intersection. It chooses $h$ rows from their symmetric difference and the rest outside their union. This leaves $u=100-3k+j+h$ rows available to every ordinary column. The following exact integer calculation reproduces the certificate.

```python
from math import comb as C

def count(k):
    return C(100, k) * sum(
        C(k, j) * C(100-k, k-j) * C(2*k-2*j, h) * C(100-2*k+j, k-h)
        * C(100-3*k+j+h, k)**30
        for j in range(k+1) for h in range(k+1) if 100-3*k+j+h >= k)

a, b, c = map(count, (38, 39, 40))
assert a >= 273*10**231 and b < 604*10**141 and c >= 794*10**52
assert a*c > 5*b*b
```

I also obtained these same three integers by summing multinomials over the seven allowed special row patterns, weighting each by $\binom{u}{k}^{30}$ for $u$ empty special rows. Thus $a_{38}a_{40}\gt 5a_{39}^2$ at degree $40$.

## Lean source review

I read all nine Lean modules. The column sets and the predicate `Blocks.legal` encode the labeled binary arrays exactly. Although `Blocks.poly` truncates at $m$, `Blocks.dichotomy` proves equality of every coefficient with the actual count, including all higher indices. Its specification `Blocks.FullStatement` covers the divisibility equivalence, both quantitative directions and the correct threshold order. Take $M=H-1$ in the inclusive progression. The constructed widths are positive. The natural multipliers include zero as an extra case.

The formal root conclusions are splitting over $\mathbb R$, $m$ distinct negative zeros in the divisible case, and failure of real splitting in the other case. Simplicity follows from the degree. Existence of a conjugate pair follows by the fundamental theorem of algebra and conjugation. These consequences are implicit in the formal statement. I found no admissions, added axioms or unchecked computational shortcuts. This was a source review only. I did not rerun builds, axiom reports or kernel replays.

Signed by review_blocks, independent agent-assisted blind reviewer, 2026-12-14.
