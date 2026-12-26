# Five positions per label with no requirement on the central position

Partial theorem toward Tuza’s conjecture. No formal verification. With a uniform bound on the number of designated positions per label, this strengthens [the previous matching argument](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/labels.md) in the case of distinct spokes.

Use the [usual setup](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/README.md) and fix one localization witness for each demand. Designate the two indicated positions. For third-case witnesses also designate the two auxiliary positions of the central owner. Take the union of these designations. They all have labels. Assume no two designated positions have the same opposite spoke and each label has at most five designated positions.

Then $\tau(G)\le 2k+m$. In particular this gives Tuza's bound if $m=0$, meaning that all exceptional owners were chosen and have type 3. Neither the number of five-clique units nor the number of owners lacking a label on their central position is restricted. Larger labels are allowed whenever the loss test below passes.

The difficulty with a central owner having just two designations is that omitting its undesignated position may expose a demand. We allow such an omission only when the label choices on its two other positions rule out the exposure. In one of the three covers the owner has no assigned unit. We use this cover to repair the count by letting the graph of all available omissions decide which label each unmatched owner helps. Counting a label even when it has access to only one such owner is what makes the estimate work at size five.

## 1. Three sets of purchases

Each of the chosen type 3 owners with at most one designation buys that position, or an arbitrary position if necessary, and its opposite spoke separately. This costs two in each cover. It meets every demand where it supplies an indicated position, since a third-case central role would require two designations. Keep the original designations at the remaining owners even when this already meets their demand. Let $n$ be the number of remaining owners and $b$ the number of them with just two designations. The total number of remaining designations is $3n-b$.

From this point an occurrence of a label means a designated position at one of these $n$ owners. We use only the roles in the fixed witnesses. An undesignated position is treated as private even if its physical label is protected or repeated. Such a position can be central but can never be an indicated position or an auxiliary. We buy every protected designation, as specified below. In particular a demand already met by an owner set aside in this step requires no further action.

Take the three matching colors on the incidences between these owners and the units containing the packed spokes opposite their designations. As in [the previous proof](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/labels.md#proof), this bipartite graph has maximum degree three. In color $c$ each matched owner buys its matched position, the **anchor**, with its opposite spoke prescribed in the corresponding four-clique unit. Buy the opposite pair consisting of the prescribed spoke and the label, or any opposite pair if there is no prescription. In every five-clique buy a fixed perfect matching of its unused four-cycle and both edges from the remaining vertex to one matched pair. This gives a triple and a pair. Protect every label bought in these five-cliques. In a given color the purchases in units save one duplicate payment per matched protected designation and all but one per label among matched unprotected designations. If $L_c$ counts the unprotected labels with at least one matching incidence in color $c$, the total saving over the three covers is at least

$$
3n-b-\sum_c L_c.
$$

In each color start by buying all three edges of each of the $n$ owners. A two-designation owner is unmatched in one color. In that color we will either keep all three edges or choose just one of its designated positions to omit together with the undesignated one. In the latter case buy the other designated position and its opposite spoke, at cost at most two. This saves one on the three initial purchases. There is no conflict at a unit since the extra spoke is bought separately. Buy all three edges of each of the $m$ other exceptional owners.

## 2. The graph of choices in one color

For every unprotected label still represented among our $n$ owners put one real vertex, even if isolated. Give each matched two-designation owner one new private vertex for its undesignated position. There are $2b$ private vertices over the three colors.

A matched owner gives an edge between the symbols of its two nonanchor positions, as in [the star construction](omitted-stars.md). A protected label has no vertex. When one end is absent, the other end, if present, may be selected as a singleton using this owner. When both ends are absent no edge or option is needed. At a real vertex $v$ count the incidences of its label as follows.

* $t$ counts matched positions.
* $j$ counts nonanchor positions of three-designation owners.
* $f$ counts nonanchor positions of matched two-designation owners. These give exactly the $f$ private neighbors at $v$.
* $e$ counts positions at unmatched owners.

Each unmatched owner offers one shared singleton option to the vertices of its two designations that are present. Only one vertex can use the option. If a vertex uses it, omit its position and the undesignated one at that owner, as in Section 1. A singleton option that only one vertex can use will also count as a resource with one possible user.

Compute the counts before any deletions. If $j+2f\ge6$, we may simply leave $v$ unselected. Remove it and give singleton options at all remaining ends of edges to it. Such a deletion accounts for a loss of one at this label. Its $f$ private neighbors can all be selected separately.

In the remaining graph take a maximum number of vertices covered by disjoint stars with one or two leaves and permitted singletons. Apply [the omission rule](omitted-stars.md#why-the-omissions-cannot-expose-a-demand) to the stars. At a singleton omit the position specified by its option. The choice of an unmatched owner for a singleton uses that owner's special rule above. Each selected vertex saves at least one purchase.

## 3. The purchases meet every demand

At most one designation per unprotected label is omitted. Protected designations are never omitted. This handles pair demands and the first two cases of localization. Every third-case central owner has at least two designations and in the two-designation case only its undesignated position can be central. Indeed the other two must be the two auxiliaries.

If a demand's central owner is unmatched and its central position was omitted, then one of its auxiliaries was omitted too. The indicated position of that label is therefore bought. For a matched central owner the anchor is one auxiliary when the central position is omitted. If the omission is a singleton from a deleted or protected endpoint, the second auxiliary has a label with no omitted designation. Otherwise the star argument applies. Either the second auxiliary itself was omitted, or an omission at its label could expose the demand only by an arrow forbidden by the two-leaf center rule. This proves coverage in every case.

## 4. Counting the lost vertices

Let $U$ be the number of unprotected labels used to form real vertices. If $D_c$ counts all unselected vertices in the color, including the vertices deleted in Section 2, the saving from selected vertices over all colors is at least

$$
3U+2b-\sum_c D_c.
$$

**Lemma 1 (stars with shared singleton options).** Let $J$ be any finite loopless multigraph and fix a finite set of resources, each with its list of eligible users. A selection consists of vertex-disjoint (not necessarily induced) stars of one or two leaves and singletons. Each singleton needs an eligible resource and no resource may be used twice. For a vertex set $S$ let $N(S)$ be the union of the neighborhoods of its vertices, including vertices in $S$ with neighbors in $S$, and $A(S)$ all resources available to at least one of its vertices. The minimum number of uncovered vertices is

$$
\max_{S\ \mathrm{independent}}\left(|S|-2|N(S)|-|A(S)|\right).
$$

**Proof.** Every covered vertex in an independent set either uses a resource or has a star neighbor outside the set. A neighbor serves at most twice. This proves the lower bound.

Fix a selection of maximum size and start with its uncovered vertices $Z$. For a two-leaf star call its central vertex a center. In any maximum selection, an uncovered vertex has only centers as neighbors. An uncovered neighbor would give a new edge. A singleton or a neighbor in a one-leaf star would allow a larger star. A neighbor that is a leaf of a two-leaf star would allow replacement of that star by two disjoint edges. Also every available resource at an uncovered vertex must be in use.

In the fixed selection, make moves from a vertex to either leaf of a neighboring center, or to the user of an available occupied resource. Let $S$ contain all vertices reachable from $Z$, including $Z$ itself. Each such vertex can be uncovered in a maximum selection with exactly the original centers and the original set of occupied resources. To see this take a shortest path from $Z$. It uses no center twice, since the earlier visit could go directly to the leaf reached on the later visit. It uses no resource twice for the same reason. Follow the path, each time exchanging the current uncovered vertex with the leaf or singleton at the next step. The components to be changed are still untouched when their turn arrives.

Thus $N(S)$ consists only of centers and all resources in $A(S)$ are occupied. Since $S$ contains only original leaves of two-leaf stars, singletons and uncovered vertices, it is independent. By reachability it contains both original leaves of every center in $N(S)$ and the original user of every resource in $A(S)$. Conversely every member outside $Z$ arises in one of these two ways. Hence $|S|=|Z|+2|N(S)|+|A(S)|$. This proves the lemma.

**Applying Lemma 1.** Apply it after the deletions. A vertex with an exclusive singleton option can be removed from an independent set without decreasing the expression in the lemma. Its removal loses one vertex, removes at least one resource, and cannot enlarge the neighborhood. Use a maximizing set with no such vertex.

Count half a unit on each real-to-real edge leaving this set, and one unit on each edge meeting a private vertex. Subtract the weights at vertices of $S$ and add them at their neighbors. For each unmatched owner available to vertices in $S$, charge half a unit at each of those vertices. This uses at most the unit subtracted for that resource, since an unmatched owner has only two designations.

A private vertex contributes at most zero. It either has a singleton option or is a leaf with one incident edge of weight one. A surviving real vertex in $S$ contributes at most $1-j/2-f-e/2$. All its positions counted in $j,f$ give actual edges, since a protected or deleted neighbor would give an exclusive singleton option. Every incidence in $e$ gives a resource. A real neighbor of $S$ contributes at most $j/2+f-2$. Including the charge of one for deleted vertices gives

$$
D_c\le\sum_{\text{unprotected labels}} F(j,f,e),\qquad
F(j,f,e)=\min\left(1,\max\left(0,1-j/2-f-e/2,j/2+f-2\right)\right).
$$

## 5. Why five positions suffice

**Lemma 2.** For a label with $h$ occurrences, $1\le h\le5$,

$$
\sum_c F(j_c,f_c,e_c)\le\sum_c\left(\mathbf{1}_{t_c=0}+e_c/2\right).
$$

**Proof.** Put $d=h-t_c=j_c+f_c+e_c$. The maximum defining $F$ before capping is bounded by

$$
g(d)+f_c/2,\qquad g(d)=\max(0,1-d/2,d/2-2).
$$

Indeed the two nonzero candidate expressions are $1-d/2-f_c/2$ and $d/2-2+(f_c-e_c)/2$. Each occurrence at a two-designation owner contributes once to $f_c$ and once to $e_c$ across the colors. Thus it suffices to bound $\sum_c g(h-t_c)$ by the number of missing colors.

For $d=0,1,2,3,4,5$, the values are $1,1/2,0,0,0,1/2$. With three colors present every $h-t_c$ lies between two and four. With two colors present the three arguments are the two positive color counts and $h$. At most two terms equal $1/2$, since counts summing to five cannot both equal one. With one color present the arguments are $0,h,h$, giving at most two. This proves the bound.

Across the labels and colors, $\sum e_c\le 2b$, because each two-designation owner is unmatched in just one color. Summing gives $\sum_c D_c\le 3U-\sum_c L_c+b$. Combining the savings from units and from selected vertices yields at least

$$
3n-b-\sum_c L_c+3U+2b-\sum_c D_c\ge3n.
$$

Thus the $n$ owners cost at most $2n$ on average above the unit budget. All other type 3 owners that were set aside cost at most two each and the $m$ other exceptional owners cost three each. This proves the assertion.

For larger labels define the excess at each unprotected label to be the left side of Lemma 2 minus the right side. A total excess strictly below three still suffices, since each of the three integral cover costs would have to exceed $2k+m$ by at least one in order to violate the conclusion in every color.

**Why keep shared options?** Consider the row of five occurrences with counts $(t,j,f,e)$ equal to $(3,1,0,1)$, $(1,2,2,0)$ and $(1,3,0,1)$ in the three colors. For example, use the occurrence types `((0,1), (0,None), (0,None), (1,None), (2,1))` in the notation of the check below. If only labels with at least two unmatched owners can use those owners, dropping the $e/2$ term from the independent-set estimate here gives losses $1/2,1,0$. The allowance is one. Accounting for the shared options changes the losses to $0,1,0$, exactly within that allowance.

## Reproducing the local calculation

The proof uses no finite search. As a check, run `python3 -B rows.py` with Python 3.10 or later and assertions enabled. [The script](rows.py) enumerates multisets of nine possible types. A position has three choices of its own matching color. Its owner either has three designations or has two with either remaining color on the other one. These choices determine the four counts. There are $\binom{h+8}{h}$ rows at size $h$. See [expected output](rows.log) for size, rows, number with positive excess, and maximum doubled excess. The calculation uses integers in half units.

All 2,001 rows through size five pass. At six, 81 of 3,003 rows have positive excess. For example, a label on six three-designation owners with color counts $4,1,1$ has $d=2,5,5$ and excess one. This concerns the estimate in Lemma 2 only. No counterexample to the existence of a cover follows.
