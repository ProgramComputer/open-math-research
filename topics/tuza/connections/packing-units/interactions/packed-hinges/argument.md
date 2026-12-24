# The extra four-clique configurations

Use the [statement](README.md) and the terms of the [proof by complementary choices](../all-leg/argument.md). A packed triangle is an owner. A page tip is the vertex off the packed edge of the page. Unpacked edges are red.

## Two kinds of owners

If an owner has pages on two distinct edges, their tips coincide. Otherwise the two pages use disjoint edges and replace that owner by two triangles. The common tip has red edges to all three vertices. Consequently the third edge has a page as well. Comparing any other page with one on a different edge gives the same tip. Thus every owner is of one of the following kinds.

* An ordinary owner has exactly one base and two legs. Choose a page as in the hypothesis.
* A clique owner $abc$ has a unique common tip $d$ and three red edges to it. We write `abcd+`. Buy any two opposite edges of this four-clique, once in each cover. This meets its owner and every page, even if the clique shares edges with another one.

Ordinary owners buy their bases. An arrow to a clique owner is never reciprocal. Buy every unpaired hinge in each cover, including hinges of this kind. The reciprocal pairs are ordinary and we use the same central and fringe choices as before. The fourth edge is dead exactly when it is absent or an ordinary base. It is live if it is red, an ordinary leg or a packed edge of a clique owner. The last case needs a side choice, since buying both central legs can leave a triangle with a clique edge uncovered. The [review example](review/review.md#clarification-required-for-the-fourth-edge) shows why.

A triangle not yet met must have two or three packed edges from distinct owners. It cannot contain a compulsory edge or use both sides of a reciprocal pair. If every packed edge belongs to an ordinary owner the common-head argument still applies. The hinges of ordinary owners in that argument need only be packed, and each unpaired hinge is bought.

## Starting at a clique edge

Suppose instead that a triangle $svz$ uses the edge $sv$ of `svab+`. It suffices to take $z$ outside the clique. If one remaining edge is red name it $sz$, by interchanging the two ends of $sv$ if needed. Expose the owners of the remaining packed edges, allowing either kind. Omit triangles with a compulsory payment or two sides of a reciprocal pair. Set aside for the next section any contact with two ordinary legs directed into $z$ with equal tips.

The calculation `seed` in [the checker](check.py) leaves a single form up to renaming,

```text
svab+ zvcb zsdb
```

Here the two legs point out of $z$. Their owners both point to $zb$. Expose this hinge's owner, then all further hinges of the resulting list. The only possible suffixes are

```text
zbea zafb
zbes
zbev
```

In each case the owner of $zb$ belongs to a reciprocal pair. Its fourth edge is dead. Neither side can receive a request or mandate, by the two `possible` tests in `exceptional`. Both central legs are therefore bought in both covers. For the suffix `zbes` they include $zs$ and for `zbev` they include $zv$.

For the suffix `zbea zafb` these central legs are $zb,za$. The ordinary owners `zvcb` and `zsdb` are both unpaired and have their hinge $zb$ paid twice by the pair. They have a free slot for each leg across the two covers. Use the slot $zv$ to buy that edge in one cover and $zs$ to buy that edge in the other.

Neither slot can be used again. For example the slot $zv$ on `zvcb` determines the owner of $zb$ and hence its tip $a$. Any primary O charge on $zv$ requires an ordinary partner with base $va$. That edge belongs to the clique owner. The secondary O charge of row 32 likewise requires an ordinary owner with that same base, as is seen by reading the tip of the owner of the connector owner's hinge. The other secondary slots are on compulsory edges. Our slot lies on a contact avoiding compulsory edges, and its owner is O, so the I rule does not apply. Finally a second occurrence of this special configuration on $zv$ would need the very same clique owner because it has to contain $va$. This fixes $s$ and the whole triangle. Count the triangle once. The same argument applies to $zs$.

## The extended common-head table

For a common-head contact $v:zt[x],s:zd[x]$ the connector is red, an ordinary leg directed from $s$ to $v$, or a packed edge of a clique owner. Expose the connector if packed, the two hinge owners and one more layer of hinges. The old 40 rows survive as necessary cases. Six more rows appear.

| Rows | Head types | New occurrence | Rule |
| --- | --- | --- | --- |
| 41, 42 | O and L | Connector hinge points to a clique owner | Request the fringe and charge O once if needed. |
| 43 | M and M | Connector hinge points to a clique owner | A central head stays bought. |
| 44, 45 | O and L | Connector belongs to a clique owner | Request the fringe and charge O once if needed. |
| 46 | M and M | Connector belongs to a clique owner | A central head stays bought. |

The connector in these rows is neither central nor a special outgoing fringe. It never causes the reversal of the global endpoint comparison. Apply the original mandate, request and comparison rules including the four new O–L requests. A primary O slot again determines the tip of its hinge owner and the base of its unique partner. Thus the new uses are compatible with all old primary and secondary charges.

All the original checks must hold in the presence of clique owners. The new calculation includes them when testing a live fourth edge, completing any hinge, placing a request, testing a mandate and joining simultaneous requests. The four extra O positions are funded by pairs that retain both central payments needed for those charges. The only simultaneous loss at central heads remains row 22 with the same 18 placements and the same opposite comparisons. The further layers at rows 29–32 remain unchanged. These facts allow the original proof and the correction from its independent review to apply verbatim to the old rows.

If there are $m$ ordinary owners the ordinary bases and all further charges from those owners cost at most $4m$ in total across the two covers. This includes the extra uses in the preceding section. The clique owners cost at most $4(k-m)$. Each cover meets every triangle, so the cheaper costs at most $2k$.

## Reproducing the local deductions

The finite reduction uses the [same exhaustive labeling and packing witnesses](../all-leg/argument.md) as before. Whenever a packed edge of unspecified kind is needed, try both orientations with an ordinary owner, and also a clique owner. In the latter case the endpoints are interchangeable. Try every possible third vertex and tip, using old labels and one fresh label at each choice. An edge required to be an ordinary leg of prescribed orientation must have an ordinary owner. Existing owners always have to be reused.

The rejection test allows a common red neighbor of an unassigned hinge, since it could be an edge of a clique owner. It still excludes common red neighbors of red edges and ordinary legs. It also excludes any hinge on a known ordinary base. Every clique word contributes exactly one packed triangle and three red edges to the augmentation test. Thus the same check for a larger packing of the exposed edges is valid. In particular, no independence of the clique owners or bound on the number of graph vertices is assumed.

The checker compares the first 40 rows to the old [atlas](../all-leg/atlas.txt) and the new six with [the extra words](extra.txt). The test of the separate configuration also requires the original triangle to avoid compulsory payments, as in the common-head calculation.

## A bound for an arbitrary maximum packing

Start with all owners of a maximum packing. Discard those without pages. Repeatedly discard each ordinary owner having no page whose hinge is an ordinary leg or a clique owner's packed edge in the remaining list. Never discard a clique owner. If $m$ owners survive, pay all three packed edges of every discarded owner and delete those edges from the graph. The surviving packing is maximum there since a larger one could be combined with the discarded triangles. The set of red edges has not changed and neither have the pages on surviving owners. The hypotheses now hold on that graph. Consequently

$$
\tau(G)\le 3(k-m)+2m=3k-m.
$$

The deletion rule is monotone and keeps the largest subset admitting these choices. A nonempty set of discarded owners still represents a deficit in the factor-two argument.
