# Paying for triangles among heads

[Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · Written partial theorems · ⬜ None · No Lean or Rocq proof.

The [local designation theorem](../local/local.md) forbids triangles among heads. Here the head graph may contain arbitrarily many triangles. The issue is that the spoke cover can drop all three sides of a triangle. Restoring selected bases and using the same triangles in a comparison packing pays for the repair.

## Statement

Let $F$ be a finite simple graph. Let $M$ be a matching outside the set of heads $U$. Add a vertex $x$ with neighborhood exactly $U$. Write $\nu$ for the maximum number of edge-disjoint triangles and $\tau$ for the minimum number of edges meeting all triangles. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Fix $q$ edge-disjoint native triangles $abR$ in $F-M$, with heads $a,b$ and exterior tip $R$. The triangle owns its base $ab$ and two legs. Each head edge is a base, since an unused edge gives another triangle with $x$. A tip incident with $M$ is exposed. A triangle $aRS$ with a single head is an ordinary contact if $RS$ lies outside $M$. For every exposed owner at most one leg may be in ordinary contacts.

Draw $a\to b$ when the leg $aR$ of $abR$ is in an ordinary contact. This uses all ordinary contacts, including those at unexposed tips. Make the following two assumptions.

- If $abR,ahS$ have exposed tips and $aRS$ is ordinary, an owner $bhT$ must have $aT$ absent.
- Call a head edge $ac$ exceptional when $a\to h$ and $c\to h$ have ordinary witnesses on different exterior labels for some $h$. Require that every exceptional edge have an exposed owner whose tip has just its two heads as head neighbors.

Then $\tau(F+xU)\le2q$ in any of these cases.

1. The exceptional edges form a matching. See the [representative argument](matching.md) and [independent review](matching-review.md).
2. The head triangles missed by the initial spoke cover all contain a common head. In particular this holds when every exceptional edge contains one fixed head, by the argument of [Lemma 1](matching.md#2-local-conclusions-and-dropped-triangles) without its uniqueness step. See the [proof by one matching](common-review.md) and [independently reviewed augmented matching argument](common-head.md).
3. There are edge-disjoint directed cycles of length three among the missed triangles such that every missed triangle shares an edge with a selected cycle. This includes the case in which all missed triangles are directed cycles. The [partner-set argument](cycles.md) finds a leg payment to omit in each cycle without exposing any new ordinary contacts. See the [independent review and exact example](cycles-review.md).

The initial cover uses the [local choices](../local/local.md#3-two-covers-from-the-same-one-step-matching) with the alternating-path vertex cover of [Lemma 2](matching.md#3-exposing-selected-sources-in-the-bipartite-matching). The second test only needs one such choice. The proof also applies to groups with separate common heads if no vertex occurs in two groups.

## Proof guide and checks

Start with the [local rank exchanges](REVIEW.md#2-rank-exchanges) that replace the triangle-free hypothesis. The [first version](arrows.md) excludes every common end at adjacent heads. The [review](REVIEW.md) proves that only distinct witness labels matter. The [outgoing center argument](star.md) explains the augmented graph before the common-head proof allows a sink. The [star review](star-review.md) includes two nontrivial examples, one with a necessary loss of a comparison pair.

With Python 3.10 or later and assertions enabled, run from this folder. Expect all three differences to be empty.

~~~sh
python3 -B check_heads.py | diff -u check_heads.txt -
python3 -B check.py | diff -u check.txt -
python3 -B cycles_check.py | diff -u cycles_check.txt -
~~~

The reviews are agent-assisted. These results leave the [unrestricted transfer](../README.md) and Tuza's conjecture open.
