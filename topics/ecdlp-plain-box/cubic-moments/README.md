# Exact second moments of small affine point counts in the cubic family

Let $p>3$ be prime, $0\le X\le\lfloor\sqrt p\rfloor$, and let $W_b(X)$ count the pairs $(x,y)$ with $1\le x\le X$ and $y^2=x^3+b$ in $\mathbb F_p$. Put $T_X=\sum_{x=1}^X\chi(x)$, where $\chi$ is the quadratic character extended by zero. Let $e_X=1$ if $p=r^2+rs+s^2$ for some $1\le r<s\le X$, and $e_X=0$ otherwise. Then

$$
\sum_{b\in\mathbb F_p^\times}(W_b(X)-X)^2
=p(X+2e_X)-X^2-T_X^2.
$$

When $p\equiv1\pmod3$, exactly one pair $r<s$ occurs in the full square-root interval. Its larger entry is the first prefix length at which the $2p$ correction appears. When $p\equiv2\pmod3$, every prefix has $e_X=0$. For example, $13=1^2+1\cdot3+3^2$. At $X=3$ the nonsingular second moment is $13(3+2)-3^2-1^2=55$.

Fix any $b_0\ne0$. Among the nonzero scalars $u$, the fraction for which $W_{b_0u^6}(X)\le X/2$ is at most $144/(5X)$ for $X\ge10$. The proof gives an exact-moment upper bound for both tails at every integer deviation threshold. The coordinate change $(x,y)\mapsto(u^2x,u^3y)$ identifies the curve models being compared. The estimate concerns their small-coordinate counts. It gives no pointwise estimate for $b=7$ and leaves prescribed-model group-element coverage open. [Proof](proof.md) · [Manuscript](paper.tex)

Kaarelson's Lemma F already bounds the same lower tail by $56/X$ in its range and proves there are at most two ordered cube collisions. The result here evaluates the second moment over all nonsingular coefficients at every prefix and sharpens that constant for the $j=0$ family. Its ingredients include the classical complete correlation of quadratic characters and the arithmetic of the Eisenstein norm. The available search leaves the precise overlap with Schumer's 1990 paper on consecutive cubes uncertain. [Kaarelson v2, Lemma F, p. 27](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=27) · [§11 Problem 1, p. 56](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56) · [Literature and eligibility](literature.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/467)

## Formal verification

**🟩 Full · Lean 4.36.0** for the exact prefix moments, the arithmetic threshold and both orbit tail estimates.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25112612.svg)](https://doi.org/10.5281/zenodo.25112612)

The official kernel and Rust Nanoda replayed the six statements from the independent specification. [Lean sources](lean/) · [Verification record](verification.md) · [Independent blind review](blind-review.md)

## Independent enumeration

Run `python3 verify_prefixes.py --max-prime 997` in this directory. It counts solutions from the affine equation and checks all 3,389 prefixes and 13,318 orbit-prefix combinations for the 166 primes in range. [Verifier](verify_prefixes.py) · [Results](finite-check.txt)
