# Allowing private four-cliques among the hinge owners

**Partial theorem.** Let $P$ be a maximum packing of $k$ edge-disjoint triangles of a finite simple graph. A page is a triangle containing just one packed edge. Suppose every packed triangle has at least one page. Those with pages on exactly one edge have a base (that edge) and two legs. For each such triangle require a page whose hinge, the segment joining the two vertices off the base, is a leg of another owner or a packed edge of an owner with pages on all three edges.

Under these hypotheses $2k$ edges suffice to meet every triangle. The [all-leg result](../all-leg/README.md) covered the case in which all owners had one base. Here any number of owners can have pages on all three edges and any of their packed edges may be used as hinges. Each such owner may use an unpacked edge in its payment. Neither the full [Tuza conjecture](https://doi.org/10.1007/BF01787705) nor the full [pure type-one problem](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md) follows.

**Formal verification — ⬜ None.** [Proof](argument.md) · [Extended checker](check.py) · [Output](check.log) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

ProgramComputer used OpenAI Codex for research, exact tests and writing. [Independent agent-assisted review](review/review.md) passed. No priority claim.

## Reproduction

Use Python 3.10 or later with assertions enabled. This check imports the packing search in the adjacent [all-leg checker](../all-leg/verify.py). In this directory run

```sh
python3 -B check.py | diff -u check.log -
```

Expect no differences. The program regenerates the previous 40 cases, [six additional rows](extra.txt) and three extensions of a separate configuration. It also checks the placements of requests, including placements that use the new owners.
