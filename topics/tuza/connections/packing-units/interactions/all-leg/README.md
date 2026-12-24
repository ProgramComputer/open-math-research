# Two covers when every chosen hinge is a leg

**Partial theorem.** Let $P$ be a maximum packing of $k$ edge-disjoint triangles in a finite simple graph. A page is a triangle with just one packed edge. Suppose each member of $P$ has pages on exactly one of its edges, called its base. The other two edges are its legs. Suppose also that for every member we can choose a page for which the segment joining the two vertices off the base is a packed leg. Then the $k$ bases and at most $k$ legs meet every triangle.

This gives a sufficient condition for [AI Math Experiments, TUZA-18, pure type one](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). It allows arbitrary outside choices into reciprocal pairs, including the [eight-vertex obstruction](../switch/README.md) to buying just the hinges. The proof needs a leg available for every choice. A member with only absent or base hinges is outside its scope. The original [Tuza conjecture](https://doi.org/10.1007/BF01787705) remains open.

**Formal verification — ⬜ None.** [Argument](argument.md) · [Local configurations](atlas.txt) · [Exact checker](verify.py) · [Independent review and second checker](review/review.md) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

## The idea

A choice can buy an edge that another choice already pays for. Keep two covers instead of deciding immediately which payment to reuse. Each duplicated payment can finance one charge on each leg of its owner across the two covers. One configuration can expose two legs at once. A common vertex order puts those two losses in different covers.

ProgramComputer used OpenAI Codex for the argument, checks, writing and independent nonblind agent review. The reviewer found that an incoming connector in row 22 can belong to a reciprocal pair. The proof uses its direction alone. The primary test also allows that case. We make no priority claim.

## Reproduce the finite proof

Use Python 3.10 or later, with assertions enabled. No additional packages are required. From this folder run the two checks separately.

```sh
python3 -B verify.py | diff -u verify.log -
python3 -B review/verify_review.py | diff -u review/review.log -
```

Expect no differences. Both logs end with `PASS`. The first checker regenerates [the 40 rows](atlas.txt) and tests the local implications in the argument. The second constructs its own rows and joins complete request patterns. These are checks of finite reductions for arbitrary graph order. Neither script proves on its own that a graph admits the required packing.
