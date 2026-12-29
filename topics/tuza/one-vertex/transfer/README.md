# Moving a triangle cover across a matching

**Partial theorems for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343).** ⬜ None · No Lean or Rocq proof. These research notes give sufficient conditions and obstructions to particular methods. The general transfer and the factor-two conjecture remain open here.

## What has to be transferred?

Write $\nu$ for the maximum number of edge-disjoint triangles and $\tau$ for the fewest edges meeting all triangles. In the [stronger question in TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17), let $F$ be a finite simple graph, $M$ a matching outside a set $U$ of heads, and $x$ a new vertex adjacent exactly to $U$. Suppose removing $M$ preserves the packing number $q$, and every maximum packing in $F-M$ uses all head edges. Must $\tau(F+xU)\le2q$? Buying the spokes back to the matching endpoints gives the reason for the question in the original reduction.

Here we require a maximum packing in $F-M$ with exactly two heads per triangle. Each such triangle has a head edge called its base, and two legs to an exterior vertex. We call this triangle the owner of its edges. The challenge is to pay for all one-head triangles, called contacts, along with the triangles on the bases. Keeping every base can cost too much, as the [two odd cycles](rows.md) illustrate.

## Which hypotheses suffice?

| Result | What it permits | Review |
|---|---|---|
| [Minimum degree two in ordinary rows](displacements/README.md#minimum-degree-two-in-ordinary-rows) | Allows shared exterior labels and drops strict expansion. Retains one active leg at most per owner. | [Independent review](displacements/paired-review/degree-review/review.md) |
| [Packed legs and paired dependencies](displacements/README.md#packed-legs-and-paired-dependencies) | Allows packed common legs and removes both pairing tests by an exchange and retirement of sources. Three local conditions remain. | [Packed legs](displacements/paired-review/packed-review/review.md) and [pairing tests](displacements/paired-review/retirement-review/review.md) |
| [Paired supports and common legs](displacements/README.md#relaxing-the-local-exclusions) | Removes the paired-support exclusion. Gives local witness tests and allows arbitrary matching contacts at an idle receiver with a free common leg. | [Paired supports](displacements/paired-review/review.md) and [deferred choices](displacements/paired-review/joint-review/review.md) |
| [Preserving every dropped base](displacements/README.md) | Reduces the two-head packing problem under the local exclusions to a subgraph of the head graph. No bound on orientation or deficiency. | [Independent review](displacements/review.md) |
| [Triangular head graphs](heads/README.md) | Three repair criteria for missed head triangles. In the directed-cycle case a choice of ordinary partners saves a payment per cycle. | [Cycle review and example](heads/cycles-review.md) |
| [Assigning ordinary labels and choosing contacts locally](local/README.md) | A one-step matching removes path restrictions. Under a local condition on the packed legs, contacts on the matching are unrestricted. | [Row review](local/support-review.md) and [local review](local/REVIEW.md) |
| [One terminal for two requests](joint/README.md) | Adjacent rows can share the allowance for a packed triangle under three explicit tests. The last part of a path supplies the packing comparison when another path claims the same owner. | [Review and exact examples](joint/REVIEW.md) |
| [Branch choices and safe switches](switches/README.md) | Adjacent active heads under a local four-cycle condition, including all triangle-free subcubic head graphs and all head graphs of girth at least five. Requires unchanged packing number after adjoining the new vertex to the graph without the matching. | [Branches](switches/branches-review/REVIEW.md) and [local condition](switches/five-review/REVIEW.md) |
| [A vertex cut and two matchings](cut/README.md) | Independent active heads, with no restriction on the number of active heads or cycles. The rank after adding the new vertex to the graph without the matching stays fixed. Head triangles are allowed. | [Proof review](cut/global-review.md) and [tests](cut/global-stress.md) |
| [A forest of contact labels](forest.md) | Arbitrary head graph when each owner sees at most one exterior contact label outside the matching. A more general two-label test is in the note. | [Proof and finite checks](forest-review.md) |
| [Switching according to the boundary](potential-scope.md) | Independent active heads, with triangles among heads allowed, whenever a suitable set of bases can switch to legs. The [weight criterion](potential.md) gives a sufficient linear test. | [Proof and scope](potential-review.md) |
| [Ordering the active heads](ordered.md) | Triangle-free heads, independent active heads and no packing gain from adjoining the new vertex after deleting the matching. Under these assumptions the result includes every instance with at most two active heads and larger systems satisfying a local order test. | [Proof and 354 chains](ordered-review.md) |
| [Repairing the matching one tip at a time](terminal.md) | Under the same packing and independence assumptions, no order is needed when the specified reachable directed cycles are absent. This is the underlying matching argument. | [Proof and matching checks](terminal-review.md) |

A head is active when it occurs on a contact outside the matching. The [nine-owner cycle](terminal.md#the-proposed-incidence-bound-can-fail-on-a-directed-cycle) defeats the original matching lift. The ordered construction covers it. The [separating family](potential.md#4-a-family-separating-the-criteria) defeats both simple orders and requires an unbounded extra cost if all bases are kept. The linear test succeeds there. Finally, the [four-swap grid](grid.md) defeats the linear test while admitting a direct choice of switches. See the [grid review](grid-review.md).

The [odd-cycle construction](cut/forests/six.md) shows that the acyclic switches need not exist. The [directed cut](cut/global-cut.md) bypasses that test and allows arbitrary head triangles consistent with independence of the active heads. The unrestricted transfer remains open. Adjacent active heads and maximum packings with other types of triangles remain obstacles.

## Reproduction

Use a C++17 compiler, Python 3.10 or later, Bash and diff. Keep assertions enabled. Run these commands from this directory. The five comparisons should print no differences.

~~~sh
out="$(mktemp -d)"
c++ -O3 -std=c++17 forest-check.cpp -o "$out/forest"
"$out/forest" | diff -u forest-check.txt -
python3 -B cycle.py | diff -u cycle.txt -
python3 -B potential-check.py | diff -u potential-check.txt -
python3 -B grid.py | diff -u grid.txt -
python3 -B grid-pairs.py | diff -u grid-pairs.txt -
~~~

The forest test covers all labeled graphs through seven old vertices up to relabeling the heads. The [terminal](terminal-review.md#positive-stress-test) and [ordered](ordered-review.md) reports include runnable supplemental tests. The family checker verifies constructions and structural hypotheses at three sizes. Its general packing bounds are proved on paper. The two grid checks use different exact enumerations.

## Sources and attribution

ProgramComputer with OpenAI Codex. All reviews were agent-assisted. The links above credit the original transfer question. See [Tuza's paper](https://doi.org/10.1007/BF01787705) for the general conjecture and [issue #343](https://github.com/ProgramComputer/open-math-research/issues/343) for the eligibility record and current external results. The [49/20 preprint](https://hexagonmath.org/pdf/2612.07236v1) reports a different general bound. Independent verification of that bound remains pending.

The [forest review](forest-review.md#source-check) records the first search on 28 December 2026. Later checks included the public TUZA-29 transfer directory, GitHub code search for “TUZA-29” with “matching transfer”, indexed searches for “Tuza matching transfer heads triangle packing” and “Tuza conjecture proof 2026 triangle packing solved”, and a direct X Latest search in Chrome. The latter explicitly returned no results for the following query.

~~~text
("Tuza’s conjecture" OR "Tuza conjecture" OR "triangle packing") (proof OR solved OR counterexample) since:2026-12-23
~~~

The search found no complete resolution. Indexing and date limits preclude a priority claim.
