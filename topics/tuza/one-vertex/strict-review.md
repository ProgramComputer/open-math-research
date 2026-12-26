# Independent review of the strict endpoint argument

Agent-assisted mathematical review, 26 December 2026. **Pass after correction.** I reviewed [full support](full-support.md), [exclusion of an unavoidable edge](unavoidable-endpoint.md), [strictness](strict-endpoint.md) and the [comparison with the twelve supports](core-comparison.md). The result gives a necessary condition for a smallest exceptional graph. Both existence of such a graph and [Tuza’s conjecture](https://github.com/ProgramComputer/open-math-research/issues/343) remain open. No Lean or Rocq verification.

## Hypotheses and price

Use the [minimum-edge exception](exposure.md) under the hereditary joint assertion. Every subgraph satisfies $\tau\le2\nu$, with equality only for graphs whose triangle components are four-cliques or five-cliques. The exception $W$ has $\tau(W)=2h-1$ for $h=\nu(W)$, clique rank at most $h-2$ and unclassified component different from a five-wheel. The conclusion concerns all nonempty matchings in every full link of $W$. [Shi’s endpoint lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L271) states the same inequality for a first failure, a different hypothesis.

At equality delete the matching $M$ and the spokes to $X=V(M)$. The $m$ matching triangles extend every packing of $B$. Each lost triangle contains a matching edge or has a link edge touching $X$ covered by the local vertex cover $C$. Thus

$$
2h-1\le\tau(B)+2m\le2\nu(B)+2m\le2h.
$$

This forces $\nu(B)=h-m$. In the classified case saving two payments suffices. In the near-tight case any duplicate payment is impossible and saving one suffices. A covered member may be omitted if all its options are paid, because a paid spoke hits its triangle at $v$. No triangle uses two matching edges.

## The classified remainder and the exposure counts

I checked the uses of [five-clique exposure](five-exposure.md), [the classified remainder exclusion](no-classified-endpoint.md) and [triangle-free remainders](residual-endpoint.md), taking the prior minimum link component order, triangle deficit, weak endpoint bound and rank-one-short shape list as inputs. The triangle-free case $m=h$ is excluded by Lemma 2 of the weak endpoint proof.

An outside vertex sees at most one vertex of an isolated clique unit. Two neighbors would give a triangle sharing a clique edge. For one fixed matching edge, the unit misses at least one endpoint and hence sees at most one mark in the entire option family. This justifies choosing unit covers one family at a time. After deleting an unavoidable edge $g$, first discard options already hit by $g$ so both marks belong to $B-g$.

No isolated unit $U$ contains $v$. Its other vertices would be unmatched and their mutual edges would gain no exposures. Even for a unit attached to a page in $B$, at most one such edge was already exposed, still too few. Put $A=V(U)\cap N_W(v)$. Two unmatched members of $A$ would yield an old triangle at $v$. Thus all edges within $A$ touch $X$ and at most one vertex misses $C$. The exposure bound $\binom{|A|}{2}+|A|$ follows from the outside-neighbor rule at each mate. The matching condition on unexposed edges gives $|A|\ge3$ in order four and $|A|\ge4$ in order five.

When $U-A=\lbrace d\rbrace$, at least $|A|-1$ positions $x$ are active. Each mate edge $x'd$ retains a triangle since only the triangle through $xx'$ can be lost. In a classified remainder it belongs to another unit meeting $U$ at $d$. For $z\ne x$ in $A$, any option with tip outside $U$ misses this other unit, since $z$ already sees $d$ there. Thus the augmentation forces every position matched with just one internal tip. Paying in the two units at distinct covered positions, one active, saves two payments.

For a whole four-clique in the link, at least four old edges need exposures outside the five-clique obtained by adjoining $v$. Each position supplies at most one. The two unused edges form a matching, so the four supplied edges form a directed cycle. Four options and two triangles on the diagonals have disjoint edges. Every other unit sees at most one mate-to-tip edge. Dropping four matching triangles and one unit triangle for those six gains one. When only five-cliques remain, two arbitrary marks per unit are payable together. Thus at most one covered member lacks a free option. An unmatched position or three covered positions with free options then give the asserted contradiction.

## Full support

In the book test there are at least three tips. The matching $yi,wj$ gives another equality, leaving no triangle at $z$. An isolated unit contains at most one tip. If it misses a base vertex, $z$ contributes at most one exposure and the matching adds at most two. If it contains both base vertices, $i,j$ are absent and each already sees the other base vertex. The only matching exposure duplicates $yw$. Three exposures are insufficient in either order.

Edges touching a vertex outside the closed neighborhood of $z$ retain a triangle. They lose none through $z$ and at most one through the matching. At least two outside vertices exist by the degree bound at any tip. Each unused tip has degree at least four on the support. These degrees exclude the wheel and missing-edge core. In a central clique with attachments, each private group needs a base vertex because tips are independent. Adjacent $y,w$ cannot occupy separate private groups. With one attachment use the central private group too.

In the unavoidable case, pages alone have at most two vertices of degree at least three. An attached unit has a private base vertex and therefore contains both $y,w$. Both must be private. In order four no remaining tip has degree as low as three. In order five at most one of the three private vertices can be a tip. No second unit is possible. Except possibly the opposite endpoint of $g$, every outside vertex lies in this unit by degree. Thus $i$ sees an outside vertex $o$ there and $iwo$ contradicts privacy.

For a general equality, a missing support vertex $z\ne v$ must be in the link and all its other neighbors are there too by the same multiplicity argument. If unmatched, the perfect matching under its cone violates the weak bound. When $zw\in M$, the remaining edges below $v,w$ form a submatching $I$. For nonempty $I$ delete $I$ and $vw$ in the link at $z$. This link is connected since $v$ is universal. Its remainder is bipartite with cover $\lbrace v,w\rbrace$, precisely where the triangle-free remainder result applies. Empty $I$ forces the excluded book by multiplicity.

## Unavoidable edge and simultaneous trades

[Shi’s one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414) applies under the hereditary assumption. Deleting an unavoidable edge from a near-tight graph of packing number $r$ forces cover number $2r-2$ and packing number $r-1$. Each resulting unit sees at most one side among all pages. If every page had a side in a unit, the unit covers could pay those sides and save the base edge. Thus a free page exists.

An attached unit through $a$ on page $abt$ cannot share a private vertex with a unit through $b$, since $b$ already sees $t$ in the first unit in $B-g$. Privacy is relative to the page component $P$. An isolated unit may still meet a private vertex. Every vertex of $P$ is within distance two of every page vertex. Hence an isolated unit meeting $P$ at $d$ contains no other page vertex. Any edge between these distinct vertices would itself be in $P$.

For a single page, its triangle is a component and can pay a prescribed mark. For multiple pages, a clean option at a position off their vertex set hits at most one page. Any selected page can be retained by avoiding its used sides in the units. A four-clique can avoid two incident edges and a five-clique can avoid any two.

For active $x$ use $xx'd$, a clean option $zz'p$ and $vxz$. The tip $p$ lies outside $U$ and cannot equal $x'$ because $x'$ already sees $d$ in $U$. The matched pairs are distinct and the two old edges in $U$ meet at $x$. If $z$ is unmatched, omit the option and require $vz$ free of the packing. Choosing $z$ off the page vertices guarantees this. When $d$ is off $P$ choose such a $z$ first, then a different active $x$. The edge $x'd$ is independently avoidable in an isolated unit. Thus $d$ lies in $P$ and all positions in $A$ lie off the pages.

A nonpage $x'd$ can obstruct a page only opposite an attached side in a four-clique. Such an edge has private ends and at most one is incident with $d$. At least two positions are active, so some active edge lies on a page and $d$ is a page vertex. Hence the opposite-edge case disappears. With at least two pages choose a side $x'd$, possible since at most one active edge equals $g$. The only obstruction to another page is a mark $z'p$ on a different page. Here $dp$ is impossible since $dzp$ would already expose $dz$. Thus $d,p$ are distinct tips and $x',z'$ are the two base vertices. Trading the page for $vx'z'$ is legal. In the single-page case two active edges give the two other vertices as $x',z'$. The option misses the whole page, so the trade works even when $x'z'\ne g$.

For a whole four-clique off the pages the directed cycle trade can retain a free page. If it contains a page vertex $r$, fix a page through $r$. Clean options at covered positions off $r$ miss it, since a page vertex outside the clique already sees $r$. A conflict between two such options would require a two-cycle of contacts. In order five choose three options off $r$ to find a disjoint pair, unless an unmatched position there already permits a one-option trade.

When no page vertex belongs to the five-clique, each of four clean options rules out at most one page. Some page avoids two, including the single-page case where all options avoid the page. For conflicting options at $x,y$, the tips must be $y',x'$. The third option at $z$ can be used with $xx'y$ and $vxz$. The mark $yx'$ lies outside units and pages, and neither endpoint belongs to the third matching pair. The matching triangle at $y$ survives.

With no isolated units, a free tip has only its two page neighbors in $P$. Any further old neighbor there would create a triangle on a free side. Full support permits at most one extra edge to $v$ and a matching edge, so the tip must equal $v$. Now the two base vertices are the only unmatched neighbors of $v$. Adding the base edge to the matching leaves the previous cover valid and violates the weak bound.

## The avoidable case

Diameter two implies that $B$ induces exactly $P$ on its vertices. An isolated unit meets $P$ in at most one vertex. For a covered position off $P$, possible tips in $P$ are independent. In the wheel this lets a minimum cover hit all possible spoke marks. In a five-clique missing an edge the only independent pair of tips is the missing pair and both relevant marks are payable together. An opposite private edge in an attached four-clique can be paid with the shared edge. Surviving mark pairs fail simultaneous avoidance only if opposite in a four-clique. A shared edge has lost its possible opposite in the attachment, so it has at most one remaining incompatible partner.

When $U-A=\lbrace d\rbrace$, choose $z$ outside $P$ first if $d$ is outside $P$. Once $d$ lies in $P$, every $z\in A$ is outside $P$. An active $x'd$ in another isolated unit is independently avoidable, leaving at most one mark in $P$. Thus $x'd,z'd$ lie in $P$ for distinct active positions with $z\in C$. A mark $z'p$ in $P$ again implies $dp$ absent.

A rim position $z'$ has at most one candidate neighbor distinct from and nonadjacent to $d$, and this mark is payable. In a clique with attachments the two marks cannot lie in one constituent clique. If $x'd$ is opposite a shared edge in an attached four-clique, then $z'$ is on that shared edge, as it sees private $d$ and external $p$. The central clique need only avoid that shared edge and possibly an incident mark. This verifies simultaneous avoidance.

For $U=A$ of order four, all other components can avoid their single mark in the directed cycle trade. In order five, an unmatched position outside $P$ permits a one-option trade. Otherwise at least three covered matched positions lie outside $P$. If the three options are disjoint, two of their marks can be avoided together by the incompatibility bound, including cases of absent marks. For conflicting options the third-position trade above works since $yx'$ is outside the entire support.

## Correction and the terminal cases

The initial draft inferred from a private vertex of degree three that $v$ lies outside $P$. This inference alone is invalid. Take four-cliques on $0123,0145,0267$, put $v=3$, and restore $46,57$ and the spokes to $4,5,6,7$. All degrees reach five despite the internal center. This tests only the degree inference. The matched set is not independent.

I checked the revised Section 4. When $v\in P$, every other vertex of degree at most four in $P$ must belong to $X$ and be nonadjacent to $v$ in $P$. Only matching endpoints gain edges there. When $v$ is outside $P$, every vertex of degree three must be matched, and every vertex of degree four must see $v$ in $W$. In a private pair of a four-clique neither vertex can equal $v$, as its partner would be an old neighbor of degree three. Both must be in $X$, contradicting independence when $C$ misses $X$. Five-clique attachments would similarly force two adjacent matched vertices if $v$ were internal. With an outside center any matched private vertex requires both other private vertices in $C$. At most one member of $X$ is central, so $2(2m-1)>m$ suffices.

For a covered member the endpoints are private to different attachments or private and central. In the first case pay a mark to the sole possible tip and save on the other attachment. In the second case a five-clique pays both its marks and the shared edge, or another attachment supplies the saving while the central four-clique pays one mark and the first attachment pays the other. This leaves two four-cliques on one shared edge. Every internal center sees a private vertex of degree three, impossible. An external center matches all four private vertices and sees some shared vertex. The private pairs and edges to that shared vertex require three cover vertices, contradicting $m=2$. The wheel instead requires a perfect matching on five rim vertices. In the missing-edge shape an internal center has too few nonneighbors and an external center gives $m=1$ but requires at least two cover vertices.

## Comparison with the prior support list

I compared [the note](core-comparison.md) with the supplied AI Math Experiments synthesis, [Chapters 7 and 8](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/manuscript.md#L398-L506) and the statements in BP066–BP068. The nine star models, two five-cliques on an edge, wheel and missing-edge graph agree. Three attachments on a triangle of a central four-clique can never be near-tight. Paying the shared edges in the attached units already hits every central face and costs $2\nu-2$. A central five-clique with a four-clique attachment reverses one star model. The listed nonwheel models have rank at least $\nu-1$. Conversely an unavoidable edge yields classified rank $\nu-1$ after deletion. The rank-one-short shape argument under resilience therefore gives precisely the stated equivalence.

The minima agree within the same fixed first failure upon dropping classified components and edges outside the support. The comparison keeps a selected triangle remainder separate from this second minimum. The revised text reports the degree and link cover bounds as lower bounds, as in (Q3). I checked attribution and scope without reproducing the external project’s full chain of results.

## Reproducible finite checks

Run the [independent checker](check_strict.py) with Python 3.10 or newer and assertions enabled. It uses only the standard library.

~~~sh
python3 -B check_strict.py
~~~

Python 3.13.5 returned PASS. The script enumerates triangles from edges. For packing it branches on taking or skipping a triangle. For covering it tries each edge of the first uncovered triangle. All comparisons use integers.

* Among 17 central shape descriptions, four triangle-attachment descriptions fail near-tightness. The remaining 13 include the two orientations of a single four-clique and five-clique attachment. The script checks 1,104 independent sets of possible tips, 2,272 permitted pairs of marks, 2,000 ordered active-position tests and 210 internal nonedges. The 49 incompatible pairs have maximum degree one within their respective shapes.
* The endpoint test allows both new edges at a matched vertex even when $v$ lies in $P$. It relaxes matching existence to necessary conditions on the endpoint set. It tests covers disjoint from that set where option payments already rule out a covered member.
* For 55 configurations with one to three pages, at least one free page and zero or one attached unit of either size per side, the script checks 2,688 choices of a nonpage edge and a page, and 30 four-triangle exchanges.
* The book test checks 2,078 local intersections retaining one representative tip besides the two chosen tips. The trade tests check all six directed cycles and 125 tip assignments for three positions, including 15 conflicts.

The page checks are bounded. The argument for arbitrary numbers of pages and the reductions from the graph hypotheses rest on the written proof.
