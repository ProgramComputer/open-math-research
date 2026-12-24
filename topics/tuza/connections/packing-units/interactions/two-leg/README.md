# Mixed hinges with a red connector

**Partial theorem.** In [AI Math Experiments' pure type-one problem](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md), the $k$ bases together with at most $k$ legs can meet every triangle containing at least one unpacked edge, simultaneously. One may also require both covers in the proof to meet every triangle containing a nonreciprocal leg hinge, and every triangle using legs from both sides of a reciprocal pair. In particular the result settles the case where the graph of the $2k$ legs is triangle-free. There is no restriction on the mixture of hinge types.

**Scope.** Pages and packed triangles are met automatically. The new assertion concerns the triangles using exactly two legs. A remaining triangle must use three packed legs of distinct owners, avoid all the specified payments and have two legs pointing to the same vertex with the same chosen tip. No claim about arbitrary such triples or the full [Tuza conjecture](https://doi.org/10.1007/BF01787705) follows. The [all-leg theorem](../all-leg/README.md) has no restriction on such triples but requires the existence of a leg hinge at every owner.

**Formal verification — ⬜ None.** [Proof](argument.md) · [Exact checks](check.py) · [Output](check.log) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

ProgramComputer used OpenAI Codex to develop the proof and checks. [Independent agent-assisted review](review/review.md) passed. No priority claim.

## Reproduction

Use Python 3.10 or later with assertions enabled. Keep the adjacent [all-leg checker](../all-leg/verify.py) in place. From this folder run

```sh
python3 -B check.py | diff -u check.log -
```

Expect no differences. The log gives 15 possible patterns, eight placements for the one repeated reverse case and a final `PASS`. The check regenerates necessary local patterns without restricting graph order.
