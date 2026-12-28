# Review of the contact-label forest argument

28 December 2026 UTC. This was an independent agent-assisted mathematical review of an identified [research draft](forest.md). I did not develop the proposed argument. I was told who prepared the draft. This was not a blind publication review. No formal proof was supplied or attempted.

**Verdict.** I find Theorem 1 and Lemma 2 correct as stated. The transfer corollary follows under its specified packing and label restrictions. This does not settle either the unrestricted matching transfer or Tuza's conjecture.

## Scope

Zsolt Tuza's [1990 paper](https://doi.org/10.1007/BF01787705) asks for at most twice the maximum triangle packing size in edge purchases meeting all triangles of every finite simple graph. Here the packed triangles have disjoint edges. I compared the formulation in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) with the [pinned AI Math Experiments question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md). In its proposed stronger transfer, a matching $M$ avoids the head set $U$, the old graph $F$ and $F-M$ have the same packing number $q$, and every head edge belongs to every maximum packing of $F-M$. The new vertex $x$ is adjacent exactly to $U$. The target is $\tau(F+xU)\le 2q$, which implies Tuza's inequality for $F+xU$ since adding a vertex cannot lower the packing number.

Theorem 1 itself uses a maximum packing of $F$ such that every packed triangle has exactly two heads and every head edge is packed. It assumes at most two distinct exterior contact labels per owner and that any leg occurring on contacts of different labels is packed. Neither a distinguished matching nor a bound on the packing number after adding $x$ is necessary. A head triangle is permitted. It is already met when every head edge is bought.

In the transfer corollary, the chosen packing of $F-M$ must have exactly two heads on each member. Compulsory use gives the remaining head condition. Each edge between exterior vertices in $M$ accounts for at most one label at any fixed owner, since both legs of that owner end at the same exterior vertex. At most one further distinct label is allowed per owner in the corollary. For an ordinary contact neither leg can be free. If both were free the contact would augment the packing. If only one were free, replacing the owner of the other leg by the contact would give a maximum packing in $F-M$ missing the removed owner's base. This contradicts compulsory use. Every leg used by two labels is therefore packed. These deductions do not establish equality of packing numbers after adjoining $x$ to $F-M$, and do not require it.

## Proof audit

1. The packing uses no exterior edges. Thus an entirely exterior triangle could be appended. The same applies to a contact whose two legs are free. After the $q$ bases are bought the only triangles still needing a purchase are contacts, and each meets the packing on a leg.
2. Incidences count owner–label pairs once, including when both legs of the owner occur on that label. Each component with $s$ owners and $n$ labels has at most $2s$ incidences, and connectedness gives at least $s+n-1$. When buying every label costs too much, equality holds in both bounds. Each owner then has two distinct neighbors and the incidence graph is a tree. Suppressing the owners creates no parallel edges, since two common owners would give a four-cycle.
3. Different labels cannot share an edge in their contacts except for a common leg. By the packed-leg premise this leg has a unique owner, making the labels adjacent after suppression. Even if both legs of this owner support both labels, each contact on one label conflicts with at most one choice on the other. The common exterior endpoint is unique, and the head of the contact fixes the other contact. Thus the conflict relation across an adjacency is a matching. Empty matchings also cause no problem.
4. A choice of one contact per label avoiding all conflicts uses no exterior edge of an owner and no head edge. Each of its packed legs is owned inside this component by the incidence definition. Thus all outside owners, including those with no contact, can be retained. Replacing the $s$ owners by $s+1$ contacts contradicts maximal size in $F$. No claims about alternative triangles, active rows or ownership of their legs enter this exchange.
5. A deepest failed vertex has only children with nonempty viable sets. A parent choice failing at a given child must conflict with every viable child choice. The matching property makes this possible only for a singleton viable set, and then for just one parent choice. Conversely, a parent choice avoiding all such obstructions extends, since distinct child subtrees have no constraints between them. Charging each failed choice to one blocking child is therefore injective. Each reached child has its single viable choice covered by the incoming payment. Apply the same rule to the remaining choices there. Distinct selected subtrees are disjoint. If $t$ vertices are reached then the $t-1$ selected edges pay for all their choices. The other $n-t$ vertex payments bring the total to $n-1=s$. A selected edge costs one leg in the original graph. There is no requirement for these purchases to be disjoint across components, since duplicate purchases could simply be discarded.
6. Components with at least as many owners as labels cost at most their number of owners by buying their labels. Summing uses at most $q$ additional edges. Owners not seeing contacts consume no second purchase. This covers the empty and zero-rank cases.

The two square examples in the earlier internal review have at most one distinct label per owner. In the [odd-cycle construction](rows.md), every owner sees the two neighboring cycle labels at one head and the matching label at the other. Forced retention of all bases there costs $4n+1$ against the budget $4n$, so simply removing the label bound while retaining that conclusion is impossible.

## Independent finite test

The [checker](forest-check.cpp) requires C++17 and assertions enabled. I ran Apple Clang 21.0.0 from this directory. The comparison should print no differences.

```sh
clang++ -O3 -std=c++17 forest-check.cpp -o forest-check
./forest-check | diff -u forest-check.txt -
```

For each old order from one through seven and each possible head count the checker fixes the heads as an initial vertex segment and tries all labelled simple graphs. This covers every choice of heads up to relabelling. It tries one triangle at each head edge with an exterior third vertex, rejecting shared edges. These are precisely the candidate owner families. It independently searches the original graph for a packing larger than the chosen family. On each maximum family satisfying the label hypotheses, it runs the recursive construction and verifies the actual purchases against every triangle of $F$ and against all bases for $x$. Counts are by graph and family, with the head count included. They are not isomorphism counts.

At order seven the check inspected 1,058,562 maximum families, of which 1,036,520 met the theorem hypotheses. Among eligible families 330,280 had a contact with a free leg, 341,810 had an alternate on a base, and 33,582 had a triangle on heads. These counts overlap. There were 20,676 components requiring the saving, of which 1,440 had at least three labels. The largest such component had four labels. All tests passed. See the [complete output](forest-check.txt). The finite check supplements the written argument.

## Source check

On 28 December 2026 UTC I checked the issue, retrieved the transfer question at its linked commit, and searched the web for `Tuza triangle packing covering conjecture solved December 2026 49/20 Shi 2612.07236`, `site:github.com TUZA-29 transfer matched spokes two heads triangle 2026 cover conjecture`, `site:x.com Tuza conjecture proof triangle packing covering December 2026`, and `Tuza A conjecture on triangles of graphs 1990 373 380 abstract`. The relevant general bound I found is [Ruilin Shi, 24 December 2026, v1](https://hexagonmath.org/pdf/2612.07236v1), a reported partial result pending independent review. The bounded search did not locate a full resolution. X indexing did not establish coverage. I had no direct browser access for this assignment. No priority claim follows from these checks.

## SHA-256 records of the reviewed drafts

```text
673a0a113d26dd785ae3bc43028d07212fef89fda98b874bbcd4721bdfdfa5bf  forest.md
dbdd3e4e094b93e900215d9ea00a8b3c047a9bf015037462102b513a66d52725  TUZA-29/B/transfer/question.md
5cf311e8b638cef00f534192e1e068485f9cd8ba8b10e3520739b64e76cc5206  forest-check.cpp
2242aa565130670dd7a7099610775957d6df26d4d6b6ba907709ffa727b2f6c6  forest-check.txt
```
