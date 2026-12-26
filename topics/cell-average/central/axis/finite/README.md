# A finite test at odd half degree

**Reviewed partial result, 26 December 2026.** A square attains the optimum of [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) in ordinary total degrees 34 and 35 at equal weights. The [perturbation argument](../../interior.md) extends the result to an open interval around equal weights. We give no explicit width.

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for research, exposition and independent agent-assisted reviews. The proof for these degrees uses a finite certificate with two arithmetic implementations. See the [original question](../../../README.md).

## Why a finite test is useful

Write $n=\lfloor k/2\rfloor=2m-1$. The [limiting argument](../README.md) works for all sufficiently large $m$, but gives no numerical cutoff. We obtain explicit bounds on where an obstruction could occur at any finite order and give a sufficient positivity test at a fixed order. It still takes an estimate uniform in $m$ or an effective threshold followed by finitely many such checks to finish the odd, equal-weight case.

* The [exchange identity](../interior/exchange.md) cancels every product layer below the top one in the difference of the two kernels. The [determinant formula](exchange-determinant.md) uses this cancellation to isolate a scalar test. See the [first review](review/README.md).
* The [first tail bound](tail.md) forces one coordinate close to an endpoint. A [mixed estimate](unequal.md) controls the other one. See the [tail review](review/tail-review.md) and [mixed estimate review](review/unequal-review.md).
* The [projection](projection.md) replaces the logarithmic second solutions by polynomials and improves the mixed estimate. For a putative interior obstruction order the reflected coordinates $x\ge y>0$. Then $a=m\sqrt{1-x^2}$ and $b=m\sqrt{1-y^2}$ must satisfy $0<a<512$ and $a\le b<4096$. These are bounds on radii, not on $m$.
* The [sampling criterion](sampling.md) excludes a zero of the projected expression throughout the deformation at $m=9$. The [axis argument](../axis.md) covers the two axes. By [continuation](../../deformation.md), the residual has a positive rule at the optimum. This gives the claim since $2m-1=17$. The [last review](review/projection-review.md) explains corrections to an integral bound and to the sampling argument.

## Reproduction

Use Python with assertions enabled, NumPy, SymPy and Clang. The recorded run used Python 3.13.5, NumPy 2.5.5, SymPy 1.14.0 and Apple Clang 21. The grid checks require C++17 and C++20 with signed `__int128`. The first grid check assumes IEEE binary64 round-to-nearest, gradual underflow and no contraction or reassociation. The second uses integer intervals.

From this directory, run

~~~sh
cd review
python3 -B ../../../infinity.py
python3 -B ../../interior/exchange-test.py
python3 -B ../exact.py
python3 -B ../denominator.py
python3 -B ../projection-check.py
python3 -B check_exchange.py
python3 -B check_projection.py
python3 -B check_tail.py
python3 -B check_unequal.py
python3 -B run_grid.py
(cd ../.. && python3 -B -c 'import finite as f; print(f.cap(9), f.one(9,*f.params(9)))')
~~~

All assertions must pass. Expect 115 transfer checks in the first projection calculation. The grid driver builds both programs in a temporary directory. Look for `PASS m=9 N=(225,135,180)` and `PASS 5563216 nodes`. The last command prints the cap 2.8 and three margins greater than 0.21. The review records explain the scope of the other checks.
