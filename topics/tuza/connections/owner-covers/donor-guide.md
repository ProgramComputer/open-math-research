# Arbitrary pair demands with two marks per chosen owner

26 December 2026 UTC. Partial result toward [Tuza’s conjecture](https://doi.org/10.1007/BF01787705). See [Tuza, Example 1, p. 706](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2), [scope and sources](sources.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the arguments, calculations and independent agent-assisted reviews. No priority claim.

## Statement

Fix a maximum packing of $k$ edge-disjoint triangles in a finite simple graph $G$. Use the [definitions of units and exceptional owners](README.md#setup). Remove the edges of all exceptional owners to form $R$. Choose $r$ exceptional owners of type 3, leaving $m$ other exceptional owners. Each chosen triangle $abc$ has a tip $t$ adjacent in $R$ to all its vertices. Mark $ab$ if the opposite spoke $ct$ belongs to the packing, and similarly for the other positions.

**Theorem.** If every chosen owner has at least two marks, then some set of at most $2k+m$ edges meets every triangle of $G$.

This gives the conjectured factor two for any graph admitting such a packing and choice with $m=0$. Repeated requests for the same edge are allowed. The [earlier theorem](uniform-guide.md) required all pair demands at one owner to use the same position. This proof removes that condition. The two-mark hypothesis still matters. In particular, treating uncovered edges of one-mark owners as [additional connectors](direct.md) changes which pairs can interact. This argument uses ordinary connectors in $R$ throughout.

## How the proof works

A common random cut covers the triangles using three chosen owners. The obstacle is paying for a triangle that uses two of them. An owner with demands at two positions can sometimes replace a purchase by paying for one of these positions. Its neighbor can then omit the corresponding purchase. This exchange can create a late request at a packed face.

1. The [geometry and probability argument](donor-geometry.md) proves which positions can interact, specifies the cover and bounds the cost of late requests. The [joint selection lemma](donor-geometry.md#4-joint-selections-at-arbitrary-distinguished-slots-of-one-label) credits duplicate purchases even when two units with a common label have no direct pair demand between them.
2. The [budget calculation](donor-budget.md) chooses a prepayment probability according to the number of participating slots at a label. It bounds the total expected cost by the stated integer. The proof reduces arbitrarily many requests to finitely many local inequalities.
3. The [geometry review](donor-geometry-review.md) records three clarifications, now incorporated. The [independent budget calculation](donor-recount.md) enumerates the prepayment sets separately and recovers the same four minima. Draft hashes refer to the reviewed versions before link and status edits.

## Reproduce the checks

Use Bash and Python 3.10 or later with assertions enabled. From this folder run

```sh
bash donor-check.sh
```

Expect `PASS two-mark cover`. The [script](donor-check.sh) compares the local review tests and both calculations of the 600,022 inequalities with their recorded outputs. The finite checks support the written arguments for arbitrary graphs under the hypotheses. The [earlier dependencies](uniform-guide.md) have their own check commands.
