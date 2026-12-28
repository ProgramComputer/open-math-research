# Independent review of the ordered marking argument

Agent-assisted mathematical review, 28 December 2026 UTC. I reviewed [ordered.md](ordered.md), [terminal.md](terminal.md) and the [pinned source question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md). I took no part in developing either note. This is a review of partial results. It supplies no Lean or Rocq verification.

**Verdict.** Both conditional bounds follow from their stated hypotheses. I found no mathematical gap. The order need only satisfy the indicated alternatives locally at each active head. The terminal argument also works with acyclicity restricted to reachable vertices as stated.

For comparison with the source, equality of the three packing numbers implies that each edge of the head graph belongs to every maximum packing of $F-M$. Any exception gives an extra triangle using $x$. The source's stronger transfer asks for a bound under compulsory edges without requiring equality after adding $x$, a maximum packing entirely on two-head triangles, or the stated head and order conditions. These broader questions and Tuza's conjecture remain open here.

These SHA-256 digests identify the drafts I reviewed before the status, links and Markdown were edited.

~~~text
bb91aa61b56054c15154ec33790a8e5e750c97c4bfe6027e46d20bb6bb803c8c  ordered.md
01e1cacdea495943779451c246085f4dfca74fa687bd36839a8bc706f098326a  terminal.md
~~~

## Shortening and exchange

1. Every exterior label is unused by the original packing. An exterior triangle could therefore be appended in $F$. A contact with no packed leg could also be appended. If an ordinary contact had only one packed leg, removing its owner frees that leg and its base. The contact and the triangle on that base through $x$ give a gain in $K=(F-M)+xU$. This proves that the initial legs of the marking process are packed.
2. A shortest bad walk consists of zero or more marking steps and one final alternate to a free leg. Each step preserves the head $a$. The same internal tip gives the same packed leg and hence the same unique owner. Erasing the intervening loop preserves the next step, even when that step is the unrestricted last alternate. The free endpoint cannot be an earlier tip. The partner tip $S$ is distinct from the start by simplicity of the contact. At any internal occurrence of $S$, the suffix starts from an active leg and shortens the walk. This establishes the distinctness needed in the exchange. A free marked leg would itself end a bad walk because initial legs are packed.
3. Distinct owners on the row and its partner give distinct neighbors $`b_i,c`$ of $a$ by disjoint bases. An auxiliary owner at step $i$ cannot use $a$ as its other head since the row already owns $`ab_i`$. Its other head cannot be another neighbor among these $`b_j,c`$, since that would complete a head triangle. Thus all auxiliary bases are different from each other and from the row and partner bases. Their other heads may repeat.
4. Under alternative 1 the auxiliary heads before the final step are constant, and the last one can continue that block or begin another. Under alternative 2, if any auxiliary head repeats, its earlier occurrence is at a marking step, so it is a later active head. The two indices have distinct $`b_i`$ and both count in $B(a,d)$, even if the second uses a free $aT$. Thus the repeat is impossible. In either case the first indices of the blocks have distinct auxiliary heads. If the last $`b_\ell T`$ is free, omit its auxiliary owner entirely. The empty list and a single final auxiliary owner both work.
5. There are $\ell+1$ row owners, one partner, and say $p$ auxiliaries removed. The replacements are $\ell+1$ shifts, the initial contact, $xac$ and $p$ auxiliary triangles. Their excess is one. At $`R_0`$ only the contact needs a leg, and at $S$ it needs the partner leg. At $`R_i`$ for $1\le i\le\ell$ the shift uses the legs to $`a,b_{i-1}`$. A block continuation uses the legs to $`b_i,d_i`$. The latter leg is available from the preceding auxiliary owner. These four heads are distinct. At $T$ the final shift uses the free leg and either a free leg or the removed auxiliary leg. The spokes used at block starts are pairwise distinct and avoid $xa,xc$. Each inserted base has just one use, and the contact label survives deletion of $M$. This checks disjointness from the untouched packing as well as within the replacements. The one-step assertion of the terminal note is the case $\ell=0$.

## Matching lift and payment

The proof uses the following properties of the marks. Initially they may be just the active legs in the terminal note.

* All marks are packed. Both legs of every ordinary contact are marked. No owner has two marks because marked heads belong to the independent set $A$.
* Every terminal is packed and unmarked. Its mate points to a head outside $A$. The native owner therefore has no mark and only one terminal. This separates native bases from marked bases.

An incidence matching chooses distinct labels for all contact incidences. Kept rule 1 contacts have different heads. A fresh incidence uses neither a mark nor a terminal and hence cannot meet an ordinary contact in a leg. Two chosen labels in $M$ have no endpoint in common. Thus the kept contacts are disjoint. A terminal selected by rule 2 is replaced by its native owner. Such a selection at $T$ uses the unique matching label there, so no kept contact on $M$ or initial conflict is possible there. This remains true when the discarded contact also used a mark or a second terminal.

An initial conflict must involve a kept matching contact and the mate of a rule 3 choice. At each $T$ there is at most one such conflict. Along the repair path, a shifted alternate retains its own terminal leg. Its other leg points outside $A$ and may displace a selected native mate. In the terminal argument this follows an arc, starting at a vertex whose mate participates in a contact on $M$. Only vertices reachable from such starts matter. In the ordered version a later displaced head would have forced a mark at the current terminal, and equality would duplicate the row base. Each displacement therefore moves strictly earlier. In both versions a repeated terminal is impossible. This simultaneously excludes reuse of the initially forbidden mate and of an already used new leg, since every nonfinal new leg is the next terminal's unique mate. The final leg is outside the selected mates. No other kept contact at $T$ can interfere since ordinary contacts use only marks. Across tips the legs are disjoint and the matching ensures distinct alternate bases. This gives a packing in $F$ of the full matching size.

Replacing a fresh vertex in a bipartite vertex cover by its sole neighbor never increases its size. Selecting a head buys its spoke and, through the one purchase per owner, **every** mark at that head. This last fact covers all alternates having a mark on the selected side, including marks acquired by closure. Unmarked alternatives at omitted bases are paid by rule 3. Rules 1 and 2 pay the contacts. The remaining triangle types are exactly those on purchased bases or spokes, since exterior and head triangles are absent. König's theorem thus gives the bound $2q$.

The stated corollaries follow. Removing leaves in the graph of common head neighbors gives alternative 1, and singleton common neighborhoods give alternative 2. In the nine-owner example the three common neighbors are $e,f,d$ for the pairs $ab,bc,ca$ respectively. The directed cycle invalidates the original matching bound there, while the ordered case applies.

## Why a returning auxiliary head matters

The following local obstruction arose in review. It tests a possible relaxation of the marking rule and does not refute either theorem.

Take owners $acS$, $`ab_i R_i`$ for $0\le i\le2$, and $`db_0R_1, eb_1R_2, db_2R_3`$. Add $`aR_3`$ and $`R_0S`$. For each $u\in\lbrace d,e\rbrace$ add two owners $`ug_u D_u, uh_u E_u`$ on fresh private heads and tips, and the label $`D_u E_u`$. Take exactly these edges and $M=\varnothing$. The head graph is bipartite, with active side $\lbrace a,d,e\rbrace$. The eleven owners give a packing.

In $K$, each private pair contributes at most two triangles. Using its ordinary contact forces both of its bases to use $xu$ if both bases are retained. Thus a gain requires eight triangles in the seven-base core. This requires the contact $`aR_0 S`$ and every core base. The contact forces $xac$, so $`ab_0`$ must shift to $`R_1`$, then $`ab_1`$ to $`R_2`$ and $`ab_2`$ to $`R_3`$. Each of $`db_0`$ and $`db_2`$ has now lost its only exterior triangle. Both require $xd$, a contradiction. Hence all three packing numbers are eleven. In the order $`a<d<e`$ unrestricted forward marking would reach the free leg $`aR_3`$. This order fails both alternatives at $a$. Placing $a$ last works.

More generally, in a stripped chain with only the row, its partner, the auxiliaries, the initial label and the free terminal edges, any gain requires all shifts by the same induction. An auxiliary at a block start cannot use its original tip after the shift. Its only other possible exterior tip is $`R_i`$, and the auxiliary head has a leg there precisely at a continuation. Thus every block start requires a spoke to its auxiliary head. A head in two blocks rules out any gain in this stripped graph.

## Independent finite check

I used Python 3.13.5 with assertions enabled. The script below constructs each stripped chain with one to six shifts, allowing the last auxiliary to be absent. It enumerates equality patterns of auxiliary heads up to renaming. It checks the proposed triangles against the edge set, then independently enumerates all graph triangles and searches all choices with a gain. There is only one triangle off the bases and one base per owner, so a gain must select that triangle and one page of every base. The program found a gain in all 95 cases with one block per head and none of the 259 cases with a return. These are tests of local exchange only. The extra private pairs in the preceding example are justified separately.

To reproduce, use Python 3.10 or later with assertions enabled. Run this command in the folder containing the review.

~~~sh
sed -n '/^~~~python$/,/^~~~$/p' ordered-review.md | sed '1d;$d' | python3 -B
~~~

In the output the pair indicates first whether each auxiliary head has one block and second whether exact search finds a gain.

~~~python
from collections import Counter
from itertools import combinations


def words(n):
    """Equality patterns in order of first appearance."""
    if n == 0:
        yield ()
        return
    for prefix in words(n - 1):
        for letter in range(max(prefix, default=-1) + 2):
            yield prefix + (letter,)


def triangle(p, q, r):
    return {tuple(sorted(edge)) for edge in combinations((p, q, r), 2)}


def test(n, word):
    tips = [f"R{i}" for i in range(n + 1)]
    neighbors = [f"b{i}" for i in range(n)]
    aux = [f"d{i}" for i in word]
    heads = {"a", "c", *neighbors, *aux}
    old = [triangle("a", "c", "S")]
    new = [triangle("a", tips[0], "S"), triangle("x", "a", "c")]
    for i, b in enumerate(neighbors):
        old.append(triangle("a", b, tips[i]))
        new.append(triangle("a", b, tips[i + 1]))
    for i, d in enumerate(aux):
        old.append(triangle(d, neighbors[i], tips[i + 1]))
        use_tip = i > 0 and d == aux[i - 1]
        new.append(triangle(d, neighbors[i], tips[i] if use_tip else "x"))

    edges = set().union(*old)
    assert len(edges) == 3 * len(old)
    edges.add((tips[0], "S"))
    edges.add((tips[-1], "a"))
    if len(aux) < n:
        edges.add((tips[-1], neighbors[-1]))
    edges.update(tuple(sorted(("x", v))) for v in heads)
    assert len(new) == len(old) + 1 and set().union(*new) <= edges
    blocks = sum(i == 0 or d != aux[i - 1] for i, d in enumerate(aux))
    valid = blocks == len(set(aux))
    assert valid == (len(set().union(*new)) == 3 * len(new))

    pages = {edge: [] for edge in edges if set(edge) <= heads}
    contacts = []
    vertices = heads | set(tips) | {"x", "S"}
    for triple in combinations(vertices, 3):
        t = triangle(*triple)
        if not t <= edges:
            continue
        bases = t & pages.keys()
        if not bases:
            contacts.append(t)
        else:
            assert len(bases) == 1
            pages[next(iter(bases))].append(t)
    assert len(pages) == len(old) and contacts == [new[0]]

    def solve(todo, occupied):
        if not todo:
            return True
        def choices(base):
            return sum(t.isdisjoint(occupied) for t in pages[base])
        base = min(todo, key=choices)
        return any(solve(todo - {base}, occupied | t)
                   for t in pages[base] if t.isdisjoint(occupied))

    return valid, solve(set(pages), contacts[0])


counts = Counter(test(n, w) for n in range(1, 7)
                 for length in (n - 1, n) for w in words(length))
print(counts)
assert counts == {(True, True): 95, (False, False): 259}
~~~
