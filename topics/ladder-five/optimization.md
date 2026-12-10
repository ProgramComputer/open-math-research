# Conditional addendum on the packed-certificate optimization

**Reviewer:** The independent agent-assisted reviewer for the cap-five theorem.

**Judgment:** The proposed optimization preserves the mathematical claim and the scope of the certificate. This judgment is conditional on the revised Lean sources building with their finite checks discharged and the resulting theorem undergoing the separate axiom and kernel checks. I reviewed the staged source and checked the integer certificate independently. I did not build or replay Lean in this addendum.

## Identity certificates

The revised `Rep` parameter is the actual radix. The identity checker requires both expressions to be represented at $B=2^{w+1}+1{,}000{,}000{,}007$ and the conservative mass of their difference to be below $H=2^w$. Suppose the encoded difference is zero. Its constant coefficient $a$ satisfies $a+B t=0$ for the integer encoding $t$ of the tail. If $t\ne0$, then $|a|=B|t|\ge B\ge H$, contradicting the strict mass bound. Thus both $a$ and $t$ vanish. Induction on the tail shows that every coefficient vanishes, so the equality holds at every real $x$. The argument needs $B\ge H$ and does not depend on parity. An odd radix prevents a factor $B^j$ from adding binary trailing zeros to an individual nonzero term. A sum can still have low-bit cancellation, so this observation supports a performance heuristic.

`direct` records the exact integer evaluation of a coefficient list and its sum of absolute coefficients. It represents the same real polynomial that the previous homogeneous encoding represented with denominator variable set to one. `sumN` takes indices from zero through $m-1$ for a sum of length $m$. In the determinant residual that gives exactly the earlier 210 lag terms. In the reflected product a sum of length $n+1$ visits the coefficient pairs $(i,n-i)$ for exactly $0\le i\le n$, with out-of-range polynomial coefficients zero. The optimized tests therefore prove the same polynomial residual and reflected-product identities.

## Sign certificates

`pos` retains the power-of-two radix, coefficient-mass threshold, range check, and bitmask. The revised patch representations specialize the generic representation to $2^{w+1}$ and `Rep.positive` requires this radix. Consequently the interval evaluations have the same encoded integers and size bounds as before. The lag signs similarly require the power-of-two representation. I found no call in the staged cap-five chain that feeds an odd-radix value to sign decoding.

## Independent arithmetic check

Run with Python 3 and `python-flint` 0.9.0.

```sh
python optimization_check.py
```

The checker uses exact FLINT integers at the odd radix, caching scalar row values and their conservative masses. All 210 stride-one residuals and all 421 reflected-product coefficient tests passed, including their strict mass bounds. This is a numerical check of the displayed integer certificates. The mass argument above is what transfers these results to polynomial identities.
