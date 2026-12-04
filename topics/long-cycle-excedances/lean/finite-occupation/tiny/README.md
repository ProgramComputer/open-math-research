# Cutoffs nine through twelve and the first size with two cycles

The relaxed slab hypotheses admit lower aspect two and minimum cutoff nine. The existing probability coefficient $61/100$ is valid from cutoff nine by the tangent inequality

$$
1/9+\log(100/61)\le61/100.
$$

The proof compares the first six terms of the exponential series with $100/61$. The positive determinant uses the same orbit and tail estimates. At aspect two the radial input still has positive lower size and the two-cycle probability baseline remains available.

The exact proposed roster contains 953 new pairs. It has 894 at cutoffs nine through twelve and all 59 pairs with $n=2k$, $13\le k\le71$. Its 109 exact scalar slabs handle 51,900 later phase cells. Exact complete polynomial evaluation and independent coefficient reconstruction confirm all 11,380 early windows and their 45,520 endpoint signs, with at most 48 coefficients per sign. The ordered window digest is `d84ef898a8cf9774fb2166960ef1c864546637c792f9855fe7642d8996df2261`. The relaxed determinant and transfer compiled and replayed in both literal pilot pairs. The complete finite campaign remains pending.

```sh
topic=topics/long-cycle-excedances/lean/finite-occupation
python3 -B "$topic/generate-windows.py" "$topic/tiny/phase-entrances.json" /tmp/finite-tiny-windows.json
python3 -B "$topic/audit.py" --tiny /tmp/finite-tiny-windows.json
```

The [boundary pilot](https://github.com/ProgramComputer/open-math-research/actions/runs/47022304096) used proof commit `c5e51297f463343c6d35c9b2a1c7f32523ca4e6b`. On the pinned Lean 4.33.1 build the original statements `RepositoryQuotientAudit.FiniteOccupationCutoff9.original_pair_40` and `RepositoryQuotientAudit.FiniteOccupationCutoff13.original_pair_26` both compiled and replayed. The two rows in each theorem use the same cutoff. The pair theorems and their quantified wrappers use only `propext`, `Classical.choice`, and `Quot.sound`. The raw log digests are `38e38d1426f36a08733a49156add4f92487a0e68660fce72e412ac481ae4b0a3` at cutoff nine and `79b3323a69a43d0a8036429635bcd7356e2bd9256a1a430e2fda2452c2f08b09` at cutoff thirteen. [Cutoff-nine report](https://github.com/ProgramComputer/open-math-research/actions/runs/47022304096/artifacts/15680646279) · [Aspect-two report](https://github.com/ProgramComputer/open-math-research/actions/runs/47022304096/artifacts/15678934021)

At cutoff nine the complete numerical fixture has 220 pairs, 3,232 early windows and 12,928 strict endpoint signs. The numerical theorem compiled in 93.48 wall seconds and replayed in 61.56 seconds on the native pinned toolchain. Its largest retained coefficient width is 48. This timing measures exact arithmetic on the provided coefficient rows.
