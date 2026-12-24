# Matroid interpretation of the pseudoforest case of Tuza's conjecture

Research checkpoint, 24 December 2026, for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). The [partial theorem](proof.md) has an [independent agent-assisted review](blind-review.md). No Lean or Rocq coverage is claimed.

## Exact translation

Let $G=(V,E)$ be a finite simple graph. The triangles are the three-element circuits of its **graphic** matroid $M(G)$. Their maximum disjoint packing number is $\nu(G)$ and their minimum transversal size is $\tau(G)$. These parameters do not change when the triangles are viewed as that circuit family. We use a second matroid on the same ground set to constrain the cover.

The bicircular matroid $B(G)$ has independent sets the pseudoforests, meaning each connected component has at most one cycle. This is also a transversal matroid. Give each edge a choice of its two endpoints as representatives. An injective choice is possible precisely for a pseudoforest. Necessity follows by counting in each component. For sufficiency, orient each cycle cyclically, each attached tree away from its root and each tree component away from any root. Choose the head of each oriented edge. See Laurence R. Matthews, [Bicircular matroids](https://doi.org/10.1093/qmath/28.2.213), 1977, pp. 213–227, and James Oxley, [Matroid Theory, Corollary 11.2.10](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=428).

The following are equivalent hypotheses for the proposed theorem.

1. A transversal of the three-element circuits of $M(G)$ is independent in $B(G)$.
2. There is a triangle cover whose edges admit distinct endpoint representatives.
3. The edges partition into a pseudoforest and a triangle-free graph.
4. The dual $B(G)^*$ has a triangle-free basis.

For the final equivalence, extend the independent transversal to a basis. Its complement stays triangle-free and is a dual basis. Conversely the complement of a triangle-free dual basis is an independent transversal. No minimality of the transversal is needed. The conclusion remains the integral inequality $\tau(G)\le 2\nu(G)$ of [Tuza](https://doi.org/10.1007/BF01787705) under this extra hypothesis.

## What the geometric lattice and exchanges give

Let $t(X)$ count tree components of $(V,X)$ including isolates. Then $r_B(X)=|V|-t(X)$. Take a spanning tree in each tree component and a spanning tree plus one cycle edge in each other component. The endpoint bound proves optimality. If $U(X)$ is the union of vertex sets of the cyclic components, the closure is

$$
\mathrm{cl}_{B}(X)=X\cup E(G[U(X)]).
$$

An additional edge raises the rank precisely if at least one endpoint is in a tree component. Hence flats consist of arbitrary tree components together with all ambient edges on the union of the cyclic components. This describes the geometric lattice directly for simple $G$. See Thomas Zaslavsky, [Bicircular geometry and the lattice of forests of a graph](https://doi.org/10.1093/qmath/33.4.493), 1982, pp. 493–511, [author copy, §2](https://people.math.binghamton.edu/zaslav/Tpapers/bglf.qjm1982.pdf). Distinguish the general forest-lattice construction using extra loops from the loopless $B(G)$ above.

In a minimum failure within this hereditary class with isolated vertices removed, the local reductions in the proof force every independent transversal to be a spanning two-factor $C$. It is a basis. Deleting $uv\in C$ leaves exactly one tree component, a path containing $u,v$. Hence every new edge incident with that path is outside the closure of $C-uv$ and restores a basis. If only one triangle $uvx$ were hit solely by $uv$, replacing $uv$ with $ux$ would retain the cover and leave $v$ of selected degree one. This is the useful exchange. The closure calculation by itself gives no constraint about which triangles survive an exchange. The additional simultaneous selection is a cycle list-coloring problem solved in the proof.

## Limits and checks

A triangle-free edge set is not generally a matroid independence system. In the diamond with triangles $abc,abd$, both triples would be circuits. Eliminating $ab$ would require a circuit inside a triangle-free four-cycle. Neither the basis description nor matroid intersection with a hypothetical triangle-free matroid gives a general proof. Likewise edge-disjoint triangle packings fail matroid augmentation. The singleton packing $abc$ cannot accept either triangle of the larger packing $abd,bce$. The packing system can be represented as the intersection of one partition matroid per graph edge, each imposing capacity one on triangles containing that edge. Those constraints are simultaneous.

The hypothesis fails for $K_7$. Every triangle cover has size at least $21-12=9$ by the triangle-free bound, whereas $r_B(E)=7$. In fact deleting a single edge still leaves a cover requirement at least eight. A blanket one-edge repair is therefore impossible. Even when an extra graph edge can be deleted to reach this class, restoring it costs at most one cover edge. The remaining obstruction is the equality case with no packing increase. The argument does not classify equality.

For each positive integer $s$, take two sets of $3s$ vertices with all edges between them and add $s$ disjoint triangles on each side. The added triangles constitute a pseudoforest cover. Pair each triangle on the first side with a distinct triangle on the second. The resulting $s$ vertex-disjoint induced $K_6$ graphs each require at least $15-9=6$ cover edges within the six vertices. Every cover must therefore have at least $s$ vertex-disjoint cycles and total graphic cycle rank at least $s$. Degrees are $3s+2$. This gives connected examples beyond bounded total cover cycle rank. Their triangle families are connected by shared edges as well. Each $K_6$ given by any pair of opposite triples has connected triangle family, and pairs sharing one triple share its triangle. For $s\ge2$ one can even pack all $6s$ internal edges as bases by sending the first side's triple $i$ to the second side's triple $i$ and the second side's triple $i$ to first side's triple $i+1$ modulo $s$, using the three different target vertices as tips. The example separates hypotheses, with no claim of novelty or near equality.

## Sources and search limits

AI Math Experiments' TUZA-22 archive contains a [two-factor reduction for the combined inequality and equality problem](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-22/notes/coordinator_pseudoforest_cover_two_factor_reduction_v1.md) and [an external conflict bound](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-22/notes/cover_component_interaction_v1.md). Both are credited in the proof. Its [one-cycle](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-22/notes/challenger_one_cycle_cover_cs_v1.md) and [two-cycle](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-22/notes/challenger_two_cycle_cover_tuza_v2.md) results bound the *total* cycle rank. They do not cover arbitrary disjoint cycles. The two-cycle result allows a bicyclic component, so the classes are not nested as selected-edge conditions.

Also checked [Shi's research notes](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/README.md) and Magicalliuning on [tight restrictions](https://gist.github.com/Magicalliuning/f1ba2afda72f22b8a3ea6f6648bc20a3/ea68f368452ea5a5afc3e50c7678ecfdee527e6a) and [connected changes](https://gist.github.com/Magicalliuning/aac5cc66ec270ef846040085d2425f35/6d9b8d1408f77ba264468b650b2d29a73a786868). These address different hypotheses. Shi's reported general factor $3462/1411$ exceeds two. No verification of that factor is claimed.

Searches on 24 December included web queries for “bicircular matroid Matthews pseudoforest transversal matroid independent vertices incidence Hall matching”, “bicircular matroid triangle hitting set triangle free edge deletion pseudoforest edge decomposition”, “triangle-free pseudoforest graph decomposition covering edges triangle transversal”, “Tuza conjecture triangle packing pseudoforest cover cycles 2026 site:github.com”, “Tuza graph triangle pseudoforest red covers 2026 site:x.com”, “Tuza triangle packing covering minimum transversals independent set bicircular matroids”, and “Tuza conjecture triangle packing Ruilin Shi Magicalliuning GitHub 2026 proof”. GitHub CLI searches covered repositories matching “tuza” and code matching “tuza pseudoforest”, followed by the tree and source files of the archive above and the public gists. No exact prior unrestricted-pseudoforest statement surfaced in these searches. Default-branch and keyword indexing can miss archived material. X was checked through web indexing only. No priority assertion follows.
