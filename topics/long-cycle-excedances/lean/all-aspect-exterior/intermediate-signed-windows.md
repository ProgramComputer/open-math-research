# Signed exterior root windows at intermediate sizes

Let $E_{n,k}$ count strict excedances of permutations whose cycle lengths
are all at least $k$. Fix $1000\le n<10000$, $4k\le n\le20k$, and
$1\le h\le\lfloor7\sqrt n/20\rfloor$. Put
$\alpha_j=[t^j]E_{n,k}(t)/j^n$ for positive $j$ and
$u=(\alpha_h/\alpha_{h+1})(h/(h+1))^n$. There exists
$w\in(17u/20,23u/20)$ with

$$
E_{n,k}(-w)=0,\qquad (-1)^{h+1} E_{n+1,k}(-w)>0.
$$

The coefficient comparison gives $u>0$ and balances the two central
terms at $u$. Bounds on the near and far coefficient ratios and on the
successor increment control both tails. The resulting endpoint signs
give an old root and the sign of the original successor at that root.
The theorem is local to each window. The ordered list of exterior
witnesses and its connection to the middle roots are subsequent proof
obligations. [Lean theorem](IntermediateOriginalWindow.lean) · [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances)

## Verification

Lean 4.33.1 compiled
`RepositoryQuotientAudit.original_intermediate_signed_window` and replayed
its kernel proof. The hosted run compiled 68 repository modules, replayed
10, and audited 16 original-proof declarations. The theorem reports
`propext`, `Classical.choice`, and `Quot.sound`. The compiler commit is
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib is
`0df444a360eaa60ab8c11dca51a86af692955474`. Bowen Zuo's supplying
source is pinned at
[`46dc6e9`](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/tree/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554).
[Hosted audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46906764305)

The checked repository commit is `f9ec2a28afd1e22d7257f7021f04b4e5ab98206b`.
The module source and compiler input share SHA-256
`29dd1e9b0d3748ab147c50f2648cff5674350e7c8a1af261e1d608a369fde638`.
The archived log has SHA-256
`e856ad9337d174e91f288e9ead99421b2e4a82cde788e90e0b381de327665833`.
The recorded source path and digest of each of the 68 compiled modules
match the local driver plan.
[Hosted log](https://github.com/ProgramComputer/open-math-research/actions/runs/46906764305/artifacts/15619173488)

With Lean 4.33.1 on the path, run the driver from the repository root.
A supplying import-object archive can be passed with `--retained-imports`.

~~~sh
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-windows.py /tmp/intermediate-windows
~~~
