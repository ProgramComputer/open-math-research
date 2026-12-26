# A common head set for a maximum triangle packing

**Partial theorem.** Suppose a maximum triangle packing admits a vertex set $U$ with the following properties. A page is a triangle with exactly one packed edge.

* Each member contained in $U$ has a page on each edge.
* Every other member meets $U$ in exactly two vertices. The edge between them has a page and neither other edge has one.

Then $\tau(G)\le2\nu(G)$. Different pages can use different tips. See [Theorem 7](all-tips.md) for the argument using local exchanges and two candidate covers. It uses the ordinary contacts in Theorem 1 below. The remaining cases include conflicting roles for the same vertex and members without pages.

**⬜ None.** No Lean or Rocq proof. See the [independent agent-assisted review](checks/review.md) and the [original conjecture and ongoing work](https://github.com/ProgramComputer/open-math-research/issues/343).

## Special case with one unused vertex

A common unused neighbor supplies all required pages. No leg can have a page, since that page and the page through the unused vertex on the base would increase the packing.

**Partial theorem.** Let $G$ be finite and simple. Suppose some maximum packing of edge-disjoint triangles leaves a vertex $x$ unused and every member contains at least two neighbors of $x$. Then $\tau(G)\le2\nu(G)$. A single packing can have both two-neighbor and three-neighbor members.

**⬜ None.** There is no Lean or Rocq proof. See [Theorem 1 and proof](theorem.md), the [independent agent-assisted review](review.md) and the [comparison with TUZA-29 and earlier work](comparison.md). The unrestricted question remains open in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

## Checks

With Python 3.10 or later and assertions enabled, run the following from this directory.

```sh
python3 -B check.py
python3 -B review.py
python3 -B all_tips_check.py
python3 -B checks/alias.py
python3 -B checks/apex.py
```

The [proof checker](check.py) classifies triples of local contacts and verifies three additional packing exchanges. Expect `PASS. 278 profiles, 16 survivors, 3 further exchanges.` The [second check](review.py) independently generates identifications and decides whether a packing gain exists. It compares each decision with the first checker. Expect six rows ending in `PPP 166 158 8`. These counts concern the local implications. The passage to arbitrary graph size uses the cycle proof in Section 4.

The last three commands check the displayed exchange templates, independent local vertex identifications and the original contact alternatives. Expect 28 templates, [664 local cases](checks/alias.txt) and [278 profiles](checks/apex.txt). The finite checks support the written arguments. They do not test all graphs.

## Review changes

The reviewed hashes are in the report. The installed text clarifies when vertex identifications are fixed and why two members at the same exterior vertex are distinct. The independent checker now has its own file. The two original checks passed. The [second review](checks/review.md) documents clarifications about the inactive members and the purchase that covers exceptional triangles.
