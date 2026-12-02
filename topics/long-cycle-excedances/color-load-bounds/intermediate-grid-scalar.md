# Intermediate exterior grid budget

Let $\alpha=[t^q]E_{n,k}(t)/q^n$ for the original permutation enumerator. Suppose $1000\le n<10000$, $4k\le n\le20k$, $p,q\ge1$, $4p^2\le n$, and $q\le\lfloor7\sqrt n/20\rfloor+1$. The scalar bounds are

$$
\frac{p}{n+1}+\frac{47}{100\sqrt k}+10^{-6}<\frac{46}{100}\alpha,
\qquad
10^{-6}<\frac{1}{1000}\alpha.
$$

The Lean statement also gives $\alpha>0$, so the two inequalities are equivalent to the corresponding ratio bounds. [Lean declaration](IntermediateGridScalar.lean) · [Central coefficient lower bound](intermediate-lower.md) · [Exterior application](../bounded-aspect/exterior.md)

Write $v=\sqrt n$, $u=\sqrt k$, and $\varepsilon=10^{-6}$. The size and aspect bounds give $31\le v\le100$, $7\le u$, $2u\le v$, and $k/v\le25$. The floor bound gives $q\le(153/400)v$. For the denominator $D=1+(8/3)kq/n$ in the coefficient lower bound and the upper budget $U=1/(2v)+47/(100u)+\varepsilon$, put $R=1+(51/50)k/v$. Then $D\le R\le27$, and the mesh condition gives $p/(n+1)\le1/(2v)$.

Expanding the product gives

$$
UR=\frac{1}{2v}+\frac{47}{100u}+\varepsilon+
\frac{51}{100}\frac{k}{n}+\frac{2397}{5000}\frac{u}{v}+
\varepsilon\frac{51}{50}\frac{k}{v}.
$$

The bounds above give $UR\le 97758259/217000000< (46/100)(99/100)$ and $\varepsilon D\le27\varepsilon<(1/1000)(99/100)$. The coefficient lower bound is $\alpha D\ge99/100$. Positivity of $D$ allows it to be canceled on both inequalities.

The exterior application supplies the separate binomial-grid and word-error estimates.

## Verification

From the repository root, run the checker with Lean 4.33.1 on the path and a fresh destination.

```sh
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-grid-scalar.py /path/to/scalar-check
```

Use `--retained-imports /path/to/quotient-import-objects.tar.zst` to reuse the authenticated archive from [run 45917288503](https://github.com/ProgramComputer/open-math-research/actions/runs/45917288503).

The build used Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. All 29 planned source paths and hashes matched the compiled inputs. The bundled `leanchecker` replayed `IntermediateGridScalar`. The theorem `RepositoryQuotientAudit.original_intermediate_grid_scalar` depends only on `propext`, `Classical.choice` and `Quot.sound`. The audit report has SHA-256 `88139b0e8ea909f0e89df1d4d16f2b8650ee73454c7cc4a77cd0a803d21af709`. [Checked source](https://github.com/ProgramComputer/open-math-research/commit/b8498a36a0204f48077c81fbdb9908153b25319f) · [Hosted audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46897778858)
