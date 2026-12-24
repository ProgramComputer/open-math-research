# Independent review of uniqueness and the five-owner check

24 December 2026. Separate nonblind, agent-assisted review by OpenAI Codex. **Verdict.** The uniqueness argument and the bound on residual demands through five owners pass. This is a partial result for Tuza's inequality, with no Lean or Rocq verification.

## No trade of type 3 owners

Fix a maximum packing in a finite simple graph. Let $H$ consist of the edges of any selected type 3 exceptional owners. Keep $R$ and the units defined by the original packing throughout. A decomposition of $H$ into triangles has exactly as many triangles as the selected family, since both partition the same edges. Substituting a different decomposition therefore gives another maximum packing.

Choose a new triangle $T=abc$. Two of its edges cannot come from the same original owner, since then they would determine that owner. Thus $T$ was a demand among three original type 3 owners. By the [distinct-tip conclusion](../localization.md), the owners of $ab,ac$ have distinct tips $s,t$ outside $T$. Delete $T$ and use $abs,act$. The two new faces are edge-disjoint. Their only edges in $H$ are $ab,ac$, now free, and the other four are $as,at,bs,ct$ in $R$.

At $a$ free the incident pair $as,at$, taking care to avoid an initially unused edge if the other edge's unit contains it. At $b,c$ free one spoke each. The three groups of units cannot share an edge between groups, because every terminal pair belongs to one original type 3 owner. These are precisely observations 1 and 3 of the pair proof. All new decomposition faces use edges of $H$, disjoint from $R$. No unchanged owner interferes with any changed unit. The substitution therefore increases cardinality by one, a contradiction. This proves uniqueness for every selected family, including any four owners supporting a proposed trade.

## Incidence calculation

For $r$ edge-disjoint triangles, prescribe one edge of each. Let $b$ be the minimum number of additional edges needed to hit all remaining triangles formed by three different owners' edges. For $1\le r\le5$ the bound $b\le\lfloor r/2\rfloor$ holds for every prescription if the edge union has a unique decomposition. The prescriptions need not be realizable by the pair algorithm for this bound.

I reran the supplied enumeration through five owners and matched its log. It groups exceptional systems by block sizes. Those sizes alone need justification to conclude uniqueness of the pattern. In each exception the shared vertices have owner multiplicities $3,3,2,2,2,2$. The two triples of owners meet in exactly one owner by linearity and the limit of five owners. The four doubletons must join all four cross pairs between the two remaining pairs of owners. Indeed the six blocks account for all ten pairs of owners, without repetition.

Denote the two triple vertices by $x,y$ and the four cross vertices by $p,q,s,t$ in row order. The four noncentral owners are $xpq,xst,yps,yqt$. The triangles $ypq,yst,xps,xqt$ cover exactly their twelve edges. This is the octahedral trade, which uniqueness excludes.

I also rebuilt the enumeration from scratch. The [independent program](trade.py) inserts each new owner on zero to three existing vertices and fills its other positions with fresh vertices. It requires disjoint sets of prior owners at the reused vertices. This condition exactly forbids repeating an edge. Sorting the resulting incidence columns retains their multiplicities and removes vertex names. Removing the last owner reverses the construction, so the recursion covers every system up to vertex renaming with the owner labels fixed.

For every system the program constructs all triangles from graph edges and computes the cost for every subset of demands by minimizing over purchases of individual edges. It tests all $3^r$ prescriptions. At $r=5$ there are 2,214 systems and 538,002 prescriptions. The 120 exceptions have $b=3$, eight in each of 15 systems. For each, the checker found four replacement faces covering exactly the edges of four original owners. Permuting the five owner labels also gives just one form even with the prescribed positions recorded. No exception occurs below five.

With Python 3.10 or later and assertions enabled, run the following command in this review directory.

```sh
python3 -B trade.py | diff -u trade.log -
```

Python 3.13.5 gave no differences from the [recorded output](trade.log). This finite check has no conclusion for six or more owners. The uniqueness proof itself has no bound on the number of owners.
