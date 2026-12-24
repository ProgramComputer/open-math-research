# Independent review of the six-owner bound

24 December 2026. Agent-assisted mathematical review. **Pass for the stated partial result.** No Lean or Rocq check. I used the edge-disjoint packing and edge-cover definitions in [Tuza, Example 1, p. 706](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2) and checked the unit, tip and pair arguments used here. The general conjecture remains open.

In [the exchange](six.md), the lists of available spokes in any one, two or three changed five-cliques have union of size at least two, four or six respectively, unless one clique contains all three specified spokes. Separation therefore forces the two stated five-cliques. Uniqueness on $17$ and $06$ prevents the changes at $7$ and $6$ from using even an initially unused required spoke of $A$. Each forced five-clique can avoid its own spoke and the sole possible shared edge. The obstruction at $37$ thus requires two packed spokes with the same opposite edge. Relabeling gives the obstruction at $46$. Separation at $67$ makes those opposite edges distinct, so the final exchange gains one triangle even if the two remaining spokes lie in one unit.

I checked that [the decomposition argument](argument.md) uses the old units after substitution. I inspected both six-owner enumerations. With Python 3.13.5 and assertions enabled, I ran the following in this directory. Each comparison produced no differences.

```sh
python3 -B test.py | diff -u test.log -
python3 -B check_six.py | diff -u check_six.log -
python3 -B orbit.py | diff -u orbit.log -
```

The 360 residual systems among 89,105 are exactly the excluded orbit. I also checked the unit payment bound by enumerating all subsets of packed edges for each maximum packing of a four- or five-clique. Repeated requests can only increase the allowance. Summing the floors yields $(r-o)/2$. Combining this with $2b\le r-h$ proves the stated criterion $2m\le h+o$ when every residual component has at most six owners. The dense-graph comparison agrees with [Baron and Kahn, Theorem 1.3](https://arxiv.org/pdf/1408.4870v2#page=2).

In [the rounding argument](rounding.md), an odd component contributing an odd unit means a component of $G$ with an odd number of chosen owners. Residual demand components can share units. For example, take three four-cliques on $utab,utcd,utpq$ sharing only $ut$ and pack $uab,ucd,utp$. Every triangle lies in a single clique, so this packing is maximum. The first two owners are isolated in the demand graph and both request $ut$ in the third clique. Thus $h=2$ and $o=0$. The criterion uses their sum and needs no comparison between them. The all-type-3 corollary takes all exceptional owners as chosen and retains the component hypothesis.
