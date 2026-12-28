# A forest of contact labels

Agent-assisted research note, 28 December 2026 UTC, for ProgramComputer's [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). [Independent mathematical review](forest-review.md). No formal verification. This is a sufficient condition for the [stronger matching transfer of AI Math Experiments, TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md).

## The bound

Let $F$ be a finite simple graph, let $U$ be a set of vertices called heads, and let $x$ be a new vertex adjacent exactly to $U$. Write $q=\nu(F)$ for the maximum number of pairwise edge-disjoint triangles in $F$. Suppose there is a packing of size $q$ in $F$ in which every triangle has exactly two heads. Call each packed triangle $abR$ an owner, its head edge $ab$ a base and its remaining edges $aR,bR$ legs. Assume all edges in $F[U]$ are bases. Lowercase vertices other than $x$ are heads. Capitals are outside $U$.

A contact is a triangle $aRS$ on one head. Its label is the exterior edge $RS$. The owner $abR$ sees $RS$ if some contact on that label uses one of its legs. An owner may see the same label on both legs. An unpacked leg is allowed on a contact.

**Theorem 1.** Suppose each owner sees at most two distinct labels and every leg used by contacts on two distinct labels is packed. Then there is a triangle edge cover of $F+xU$ of size at most $2q$ containing every base.

Thus the head graph need not have any girth restriction. In the matching transfer, take the packing in $F-M$, of size $q=\nu(F-M)=\nu(F)$. It contains all head edges if those edges are compulsory in $F-M$. Each owner sees at most one label of $M$, since $M$ is a matching with endpoints outside $U$. A leg used by two contact labels is used by an ordinary contact. Both legs of an ordinary contact are packed. Otherwise one could append it or replace a single owner with it in $F-M$, exposing a compulsory head edge. So the theorem applies when each owner sees at most one distinct ordinary label, meaning a label outside $M$. It does not require the extra equality $\nu((F-M)+xU)=q$. It does not handle the previous [odd cycles](rows.md), where each owner sees three labels and retaining all bases can exceed the target.

## Proof

Buy all $q$ bases. They cover the triangles at $x$ and every triangle of $F$ with at least two heads. No triangle on exterior vertices exists, since such a triangle could be appended to the given packing. It remains to cover the contacts with at most $q$ further edges. Each contact uses at least one packed leg, since otherwise it too could be appended.

Make a bipartite graph with one vertex per contact label and one per owner seeing some label. Join owners to the labels they see. In any connected component with $n$ labels and $s$ owners, the number of graph edges is at most $2s$ and at least $n+s-1$. If $n\le s$, buy every label of the component.

Otherwise $n=s+1$, every owner in the component has degree two, and the component is a tree. Contract the two-edge paths through the owners to get a tree on its labels. In particular every two adjacent labels have exactly one common owner. Any two contacts of different labels sharing a leg do so on a packed leg by hypothesis. Its owner lies in this component and supplies the adjacency between those two labels. Therefore nonadjacent labels cannot have conflicting contacts.

For adjacent labels, conflicts between their contact choices form a matching. Indeed, distinct labels that meet have just one common exterior vertex. A pair of contacts conflict exactly if they use the same head and this common exterior vertex. A label and a head determine at most one contact.

One cannot select one contact per label in the tree with no conflict. Such a choice would give $s+1$ pairwise edge-disjoint triangles, all disjoint from the owners outside the component, so it would enlarge the original packing. The next lemma converts failure of this choice into a saving in the cover.

**Lemma 2.** Suppose every vertex of a tree has a finite nonempty set of choices. On each tree edge some pairs of choices conflict and those pairs form a matching. There are no other conflicts. If no conflict-free selection of one choice per vertex exists, one can cover all choices with at most $n-1$ payments, where a payment covers either all choices at a single vertex or both members of one conflicting pair.

*Proof.* Root the tree. A choice is viable if it extends to a conflict-free selection in the subtree at that vertex. For each child with a nonempty viable set, at most one parent choice can fail because of that child. Such failure requires the child to have a single viable choice, which conflicts with this parent choice. Conversely a parent choice avoiding all these failures extends by combining the child selections independently.

Take a deepest vertex with no viable choice. For every choice there, select a child blocking the choice, and pay for the conflicting pair. Different choices use distinct children. At each selected child the unique viable choice has already been covered. Repeat there for all remaining choices, each of which is blocked by a child of its own. The process ends by finiteness. On the resulting subtree of $t$ visited vertices, the $t-1$ payments on its edges cover every choice. Pay at the other $n-t$ vertices individually. This proves the lemma.

In the contact application a payment at a vertex buys its exterior label. A payment on a conflict buys the shared leg. Hence this component costs at most $n-1=s$. Summing over the components completes the proof. No claim about the unrestricted transfer follows.

## Source and status check

On 28 December 2026, the current issue text and the three latest comments on [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) and [external issue 312](https://github.com/1337isnot1337/solved-conjectures/issues/312) did not report an unrestricted solution. Web queries included `"Tuza" "triangle" proof December 2026 49/20 Shi conjecture full graph bound`, `"Tuza's conjecture" triangle solution solved packing site:github.com OR site:x.com December 2026` and `site:arxiv.org Tuza conjecture general solution 2026 2 triangle packing covering`. GitHub issue search used `"Tuza" conjecture`, sorted by update time. [Shi's 24 December preprint](https://hexagonmath.org/2612.07236v1) proposes a general bound of $20\tau\le49\nu-c\sqrt{\nu}$, which is not the full factor two. Independent check of that bound remains pending. No complete solution was located by this bounded check. The X index did not establish coverage, and direct browser access was outside this assignment. No novelty or priority claim is made.
