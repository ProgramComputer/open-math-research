# Original exterior coefficient lower bound from size 1,000

Let $E_{n,k}(t)$ count permutations with all cycle lengths at least $k$, by strict excedances. Put $a=kp/n$ and $alpha=[t^p]E_{n,k}/p^n$. For $1000le nle10000$, $4kle nle21k$, and $1le plelfloor7sqrt n/20floor+1$,

$$
alphagerac{99}{100(1+(8/3)a)}.
$$

The polynomial rank condition $400(p-1)^2le49n$ is equivalent to the stated floor bound. The aspect and size endpoints also allow the successor row of the range $1000le n<10000$, $4kle nle20k$. The theorem supplies the old and successor coefficient lower bounds in the exterior argument. [Written exterior proof](../bounded-aspect/exterior.md) · [Lean declaration](IntermediateColorLower.lean)

## Orbit lengths and the run-color transform

Rank one is exact, with $alpha=1$. For all positive ranks in the stated range, $ple36$ and $nge83p$. Below rank 13 this follows directly from $nge1000$. At and above rank 13, expand
$400(p-1)^2-49cdot83p$ about $p=13$ to obtain $400(p-13)^2+5533(p-13)+4729ge0$.

Put $b=lceil4a/3ceil$, $d=2b-1$, and $r=exp(-n/(32p))$. The aspect bound gives $1le ble p$. If a color orbit has length $jge b$, its mean label load is at least $4k/3$. Its probability of receiving fewer than $k$ labels is at most $r^j$. The expected number of marked light orbits is bounded by

$$
sum_{j=b}^p rac{r^j}{j}lerac{r^b}{b(1-r)}.
$$

This unconditional first moment bounds the loss relative to the probability that the color permutation has no orbit shorter than $b$. The first nine terms of the exponential series at $83/32$ exceed $40/3$, so $r<3/40$.

For $b=2$, multiplying the first-moment bound by $d$ gives at most $27/2960$. For $bge3$, use $d/b<2$ and $r^ble r^3$ to obtain $27/29600$. Both are below $23/2500$. The baseline color-permutation mass is at least $1/d$. At $b=1$ the baseline is one and the loss is at most $3/37$.

The exact original run-color transform gives a difference at most $2n(1-1/p)^n$ between the acceptance probability and $alpha$. Uniformly in this range the difference multiplied by $d$ is below $10^{-6}$, using $dle72$, $nle10000$, and $(1-1/p)^nleexp(-n/p)<2^{-50}$. For $bge2$ this gives $dalphage0.99$, and $dle1+(8/3)a$. For $b=1$ and $pge2$ it gives $alpha>0.90$, while $age2/21$ makes the target less than $0.80$.

## Verification

The Lean declaration `RepositoryQuotientAudit.original_intermediate_front_alpha_lower` uses the original permutation enumerator. Its pinned build and replay are pending.
