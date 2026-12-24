# Blind review of the prescribed-packing cover bound

24 December 2026. Agent-assisted review. I read the anonymous manuscript
and reconstructed its argument before inspecting the ten Lean files.
The reviewed draft has SHA-256
`7839ff5eb877bfa23cca4640dfa5979462ff7d8e7f2c768e801f0a63384a221f`.

## Verdict and scope

**Pass for Theorem 1.** I found no mathematical gap. For every prescribed
maximum packing $P$ of a finite simple $K_4$-free graph, the argument
constructs a cover $C\subseteq E(P)$ with $|C|+a+r\le 3|P|$. Neither the
choice of a special maximum packing nor a bound on edge multiplicities is
needed. The path example correctly shows dependence of $a$ on the packing.

I compared the question with [Tuza's 1990 paper](https://doi.org/10.1007/BF01787705)
using the [reproduced abstract](https://www.researchgate.net/publication/226919344_A_conjecture_on_triangles_of_graphs).
The publisher page was inaccessible to me. The formulation with an upper
bound on packing size is equivalent to the one with $k=\nu(G)$. Here
$\tau(G)\le |C|\le 2k$ when $a+r\ge k$, with strict inequality when
$a+r>k$. The estimate alone gives no factor of two when $a+r<k$.
The manuscript leaves both the general $K_4$-free case and unrestricted
Tuza open.

For [candidate T1](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md),
assume also that all owners are active. Lemma 2 gives exactly one base
per owner. The $k$ bases form a set $R$ contained in every supported
cover, since each has a page with no other packed edge. Hence
$C\setminus R$ lies in $E(P)\setminus R$, meets every triangle of $G-R$
and has size at most $(2k-r)-k=k-r$. This proves the $K_4$-free portion
of T1 with a saving of $r$. T1 allows four-cliques and remains outside
the proved scope in that generality.

## Checks on the argument

1. Two pages on different bases of one owner either have a common tip,
   completing a four-clique, or can replace that owner together. For
   owners sharing a vertex, the tip of each page lies outside the other
   owner. Its edge to that vertex is either red or absent. Thus a shared
   page edge forces equal tips and a common base endpoint.
2. A residual triangle uses one leg per touched owner. Each replacement
   page shares no edge with it because its base is selected and its tip
   cannot occur with the apex. Any choice of pages must therefore have
   a collision. Two incoming legs identify it uniquely. Varying one page
   while holding the other fixed forces both owners to have a single page.
3. Two marks at one owner give witnesses sharing only $v$. Equal partner
   apices would complete a four-clique with the owner. Equal opposite
   partner base endpoints would complete one with $x,z,t$. Reuse of
   $zt$ is impossible. Thus the partner pages share only $x$. They share
   no edge with either witness because $x$ is nonadjacent to $v$ and
   their bases were selected.
4. Every blue connector points out of $v$. Its owner's page omits $v$
   and contains $w$ or $u$. Both are distinct from and nonadjacent to
   $x$, so the page omits $x$ too. This excludes all red
   edge conflicts with witnesses and partner pages. Distinct connector
   owners share their apex, ruling out collisions of their pages.
   Counting owners once handles both connectors on the same owner.
   The proposed exchange gains exactly one triangle in every case.
5. Marking meets every residual triangle. The per-owner costs of at most
   three, two and one give $3(k-a)+2(a-r)+r=3k-a-r$, including $k=0$.

## Formal coverage

`SupportedCover.Claim` in `Specification.lean` spells out a finite simple
graph, unordered nondiagonal pairs, three-cliques, edge-disjointness and
maximum cardinality against every packing. Page membership tests
intersection with the whole support. The two filters count owners and
require distinct page triangles for multiplicity. All adjacent triples
must be covered, and the same graph-edge set must satisfy support, the
subtraction bound and both threshold implications.

`Setup.exchange` indexes replacements by owner.
`Residual.forced`, `Residual.rigid`, `Witness.impossible` and `Marked.unique`
implement the exchanges and uniqueness checks.
`TuzaMarking.marking` proves the additive form, avoiding any ambiguity
about natural subtraction. `TuzaMarking.supported_cover` supplies
`SupportedCover.verified` in `Comparison.lean` directly. The source covers
the full stated cover estimate. The extremal notation and the deduction
for $G-R$ above are paper consequences. I did not run Lean, check an
export, audit compiled axioms or render a PDF in this review.

## Readability

The proof outline and two tables make the exchange easy to reconstruct.
Three minor edits would help. In Section 1 replace “These edges meet every
triangle” with “The blue edges meet every triangle” and define meeting
an owner as sharing an edge. In Section 2 explicitly subtract the $k$
forced bases as above. This makes the comparison with T1 immediate.
I checked the relevant passages in the cited TUZA-18 and TUZA-19 notes,
the overlap-three argument, Zhou, Vuong, Peng and Wu, and the cited
Chalermsook et al. preprint. The distinctions drawn in Section 2 are
consistent with those passages. This review makes no priority judgment.

## Response to the review

The revised introduction specifies that the blue edges meet all triangles and defines what it means for a triangle to meet an owner. Section 2 now subtracts the forced bases explicitly. The changes leave Theorem 1, its proof and the ten reviewed Lean sources unchanged. The separate [verification record](verification.md) covers the executable checks.
