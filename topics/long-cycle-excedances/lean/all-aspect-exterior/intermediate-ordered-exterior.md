# Ordered exterior roots below size 10,000

For $1000\le n<10000$ and $4k\le n\le20k$, put $H=\lfloor7\sqrt n/20\rfloor$. There are $H$ strictly increasing positive moduli $w_1,\ldots,w_H$, all below the modulus of the first integer angular sample. The original permutation row satisfies $E_{n,k}(-w_h)=0$. Its actual successor satisfies $(-1)^{h+1}E_{n+1,k}(-w_h)>0$ for $1\le h\le H$. The middle witnesses are still needed to exhaust the degree and identify the ranks in the complete root list.

The open interval at index $h$ runs from $17u_h/20$ to $23u_h/20$, where $u_h$ balances the absolute values of the two adjacent monomials. The normalized coefficient bounds give $20u_h<u_{h+1}$. At the terminal index $H\ge2$, the coefficient ratio is at most $(128/25)(3/2)$. This places the upper endpoint $23u_H/20$ below the separately checked integer-sample bound. [Signed-window proof](intermediate-signed-windows.md) · [Scale bounds](IntermediateScaleOrder.lean) · [Ordered-root theorem](IntermediateOrderedExterior.lean)

## Lean verification

The checked theorem is `RepositoryQuotientAudit.original_intermediate_exterior_roots`. The source build used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and Bowen Zuo's version 1.2.0 sources at `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The hosted run printed the full theorem type, compiled 73 repository modules and replayed 12 with the bundled `leanchecker`. All 19 named axiom reports passed. The final theorem uses `propext`, `Classical.choice` and `Quot.sound`. [Run and job](https://github.com/ProgramComputer/open-math-research/actions/runs/46909797484/job/143561789308)

From the repository root, use the pinned toolchain and a fresh directory.

```sh
python3 -B topics/long-cycle-excedances/color-load-bounds/check-intermediate-windows.py --ordered --plan
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-windows.py --ordered /tmp/lean-intermediate-ordered-exterior
```

The checked commit is `0dd4a0120c97b5c4b315b503e7eb78ab5310d2fb`. The verification log has SHA-256 `326b529deccb788eda9493aebfd269cbdac2859416fe7b3bb218cdbc169d6ada`. Archive `15622630534` has SHA-256 `a16106e91148e802d5934a43573da82f1a479ef64cb2d2116349b11c83b19195`. An earlier run reached the two scale declarations but stopped because the strict compiler rejected an unnecessary tactic combinator. The successful run used separate field simplification and ring steps. The full conjecture has partial Lean coverage.
