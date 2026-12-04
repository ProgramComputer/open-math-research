# Verification record

On December 4, 2026, [run 47342453519](https://github.com/ProgramComputer/open-math-research/actions/runs/47342453519) built [the endpoint argument](../../shared/lean/Endpoint.lean) at commit `50f7ab8f698558625cfa229ec482e84d7307dd49`. Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned through [the shared project](../../shared/lean/publication/) and [preparation script](lean/prepare.sh). From the repository root run

```sh
bash topics/semiorders/lean/prepare.sh
cd .semiorder
lake exe cache get
lake build Endpoint
```

Both `#print axioms Semiorder.endpoint_step` and `#print axioms Semiorder.interval_induction` reported only `propext`, `Classical.choice` and `Quot.sound`. The interval theorem assumes initial root lists, degree steps, positive leading and constant coefficients and strict positivity of the endpoint determinant on the negative axis. It does not identify the polynomials with semiorders or discharge the positivity assumptions. No independent kernel replay or end-to-end formalization is claimed.

## Exact computations

From this topic directory run

```sh
uv run --with sympy==1.14.0 python verify-width-three.py
uv run --with sympy==1.14.0 python verify-interpolation.py
uv run --with python-flint==0.9.0 python check_endpoints.py
```

Both symbolic checks passed, including the five rational intervals for the interpolation certificate. See the [independent review](review.md). The [finite determinant check](check_endpoints.py) passed for all 290,511 connected profiles of sizes 2 through 13, without a width bound. [Counts by size](endpoints.txt)

A profile records each vertex's number of strict predecessors, necessarily a nondecreasing sequence bounded by the zero-based index. Connectedness requires a strict inequality at each positive index. For each possible first label with no predecessors, delete it and reduce every predecessor count whose initial segment contained the label by one. The new first label contributes an extra descent exactly when smaller than the deleted one. This computes the ordinary descent polynomial independently of the path-square recurrence. The test removes factors of $-t$, checks the sign at zero and uses either the coefficient signs after reflection or exact Sturm variation at negative infinity and zero to exclude every negative zero of the determinant. The finite check is diagnostic only.

Grouping by first label does not in general give pairwise interlacing. For profile $(0,0,0,2,2)$ the first and third groups have polynomials $1+5t+2t^2$ and $t(1+t)^2$. The repeated root at $-1$ prevents alternation.
