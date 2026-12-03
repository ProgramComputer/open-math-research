# Cutoffs nine through twelve and the first size with two cycles

The relaxed slab hypotheses admit lower aspect two and minimum cutoff nine. The existing probability coefficient $61/100$ is valid from cutoff nine by the tangent inequality

$$
1/9+\log(100/61)\le61/100.
$$

The proof compares the first six terms of the exponential series with $100/61$. The positive determinant uses the same orbit and tail estimates. At aspect two the radial input still has positive lower size and the two-cycle probability baseline remains available.

The exact proposed roster contains 953 new pairs. It has 894 at cutoffs nine through twelve and all 59 pairs with $n=2k$, $13\le k\le71$. Its 109 exact scalar slabs handle 51,900 later phase cells. Exact complete polynomial evaluation and independent coefficient reconstruction confirm all 11,380 early windows and their 45,520 endpoint signs, with at most 48 coefficients per sign. The ordered window digest is `d84ef898a8cf9774fb2166960ef1c864546637c792f9855fe7642d8996df2261`. The relaxed determinant and joined finite Lean verification remain pending.

```sh
topic=topics/long-cycle-excedances/lean/finite-occupation
python3 -B "$topic/generate-windows.py" "$topic/tiny/phase-entrances.json" /tmp/finite-tiny-windows.json
python3 -B "$topic/audit.py" --tiny /tmp/finite-tiny-windows.json
```
