# Pointwise bound for the original Fourier trace

[`original_scaled_trace_of_circle_budget`](OriginalIntermediateTwoCircleTrace.lean)
uses the literal permutation numerator. The finite Taylor identity
evaluated at $w/r$ converts its exponential to the actual numerator at
$w$. Evaluating the same identity at $p/r$ gives the denominator in $W$.
The degree zero term vanishes. The coefficient bound uses degrees one
through $k-1$, including the linear term. On a circle of radius $R$, the
positive pole gap controls the logistic denominator. Combining that
bound with the exponential numerator and cancelling the norm at $p$
gives $W|f(x)|\le S/100$ for every real $x$.

The [hosted build](https://github.com/ProgramComputer/open-math-research/actions/runs/46960933570)
passed at source commit `cfeafdf` on Lean 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. It compiled 126 repository
modules and replayed `IntermediateScaledTrace`,
`OriginalWideScaledTraceBoundary`, and `OriginalIntermediateTwoCircleTrace`.
All six audited declarations used only `propext`, `Classical.choice`,
and `Quot.sound`. The retained log has SHA-256
`b83d9e8e8687f5f13048fd1ff65a2372a566a4cfd7ee6d8611cf7bbbd53c8796`.

The [original endpoint checker](check-original.py) rebuilds this module
with the current research pins and instantiates its hypotheses using the
rational ledger.
