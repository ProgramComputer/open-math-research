# An unused vertex with two neighbors per packed triangle

**Partial theorem.** Let $G$ be finite and simple. Suppose some maximum packing of edge-disjoint triangles leaves a vertex $x$ unused and every member contains at least two neighbors of $x$. Then $\tau(G)\le2\nu(G)$. A single packing can have both two-neighbor and three-neighbor members.

**⬜ None.** There is no Lean or Rocq proof. See [Theorem 1 and proof](theorem.md), the [independent agent-assisted review](review.md) and the [comparison with TUZA-29 and earlier work](comparison.md). The unrestricted question remains open in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

## Checks

With Python 3.10 or later and assertions enabled, run the following from this directory.

```sh
python3 -B check.py
python3 -B review.py
```

The [proof checker](check.py) classifies triples of local contacts and verifies three additional packing exchanges. Expect `PASS. 278 profiles, 16 survivors, 3 further exchanges.` The [second check](review.py) independently generates identifications and decides whether a packing gain exists. It compares each decision with the first checker. Expect six rows ending in `PPP 166 158 8`. These counts concern the local implications. The passage to arbitrary graph size uses the cycle proof in Section 4.

## Review changes

The reviewed hashes are in the report. The installed text clarifies when vertex identifications are fixed and why two members at the same exterior vertex are distinct. The independent checker now has its own file. Both commands passed.
