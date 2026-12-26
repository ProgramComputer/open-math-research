# Independent review of the clique packing gap

Agent-assisted mathematical review, 26 December 2026, for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Verdict.** I found a gap in the first draft of [the clique packing gap](paired-rank.md). The revised Lemmas 2 and 4 resolve it. I found no further gap in Theorem 1 or Corollary 6. The conclusion concerns the particular remainder $R$ of [the paired remainder proof](paired-remainders.md), under its first-failure hypotheses. It gives no unrestricted proof of Tuza’s conjecture. No Lean or Rocq verification is claimed.

I used [the independently checked properties of the paired remainder](remainders-review.md). It has $\nu(R)=h$ and $\tau(R)=2h-1$. No edge is unavoidable. Removing the edges of any triangle in a maximum packing leaves an unclassified graph. At each $t\in T$ the two restored bases admit pages with distinct tips, and a maximum packing cannot avoid all four old edges of those pages. All four labels occur. These last properties are crucial.

## Objection and resolution

The first draft tried to enlarge a four-clique unit when another four-clique shared a face and the three new spokes had no other unit. The two tips need not be adjacent. Consider the four-cliques $abci$ and $abcj$ with $ij$ missing. This graph has nine edges and seven triangles. Three packed triangles would have to use every edge, which is impossible at the two vertices of degree three. Two are attainable by taking different core pairs at $i$ and $j$. The three edges on $abc$ cover all triangles and two edges can meet at most six. Thus $\nu=2$ and $\tau=3$. The rank of the single unit $abci$ is one.

Every edge can be avoided in a maximum packing. The core triangle cannot be in a maximum packing since it intersects every other triangle in an edge. Up to symmetry deleting any packed triangle amounts to deleting $iab$, leaving triangles $jac,jbc$ as an unclassified component. Thus even the two deletion restrictions do not preclude this example.

I reported this objection and suggested using the marks in the paired remainder. The revision treats the missing edge as a separate third shape. The three external triangles on $j$ exhaust the family. If $ij$ existed, $ija$ would be another external triangle on the unit edge $ia$. No other unit can meet the central graph in an edge in this case.

Each bipartite link meets this shape in at most three vertices. Choose $t$ outside it, using $|T|\ge4$. A single internal mark is avoidable by choosing distinct core pairs at the tips. Two internal marks have to be $up,vq$. If $pq$ existed, the old triangle $tpq$ would meet the shape in an edge and introduce an unlisted triangle. Therefore $p,q$ are the two nonadjacent tips. Omitting $u$ in the core pair at $p$ and $v$ in the core pair at $q$ gives distinct pairs and avoids both marks. The remaining units can avoid their own marks independently. This closes the gap.

## Classification check

I tested the argument for an arbitrary maximum-rank collection, allowing different units to share one vertex. A unit contributes its rank to a packing and twice its rank to a lower bound on the cover cost. Hence $r\le h-1$. Assume $r=h-1$. A maximum packing now needs an external triangle. A common edge of all external triangles would be unavoidable. Minimum unit covers cannot meet all the external triangles, since together they cost $2r$.

A pair of external triangles sharing no edge can be added to optimum unit packings unless some four-clique unit has two opposite contacts. Each external triangle uses at most one edge per unit. Two incident contacts in a four-clique can be avoided by taking the opposite face, and any two edges of a five-clique lie in a four-cycle whose complement consists of two edge-disjoint triangles. I checked both branches of the resulting conflict condition.

* If all external triangles share edges pairwise, the absence of a common edge forces three or four faces of one four-clique. In the three-face case a five-clique unit containing the fourth face could pay that entire face. For a four-clique unit, a spoke in another unit together with the opposite unit edge would meet all external faces. Without such a spoke this is the missing-edge case above. With four external faces, two contacts cannot belong to one unit, since their ends would include a face. Opposite contacts pay for all four faces. If all contacts meet a single vertex, the opposite face can be packed with unit optima. Deleting its edges destroys every external triangle and keeps every unit, contradicting [Theorem 6](paired-remainders.md). The remaining contacts form exactly a triangle.
* Otherwise write a conflicting pair as $abp,cdq$ at opposite edges of $Q=abcd$. Another unit meets $Q$ in at most one vertex. Thus triangles contacting $Q$ cannot conflict through opposite edges of a second unit, as these would require distinct endpoints in $Q$. If $p\ne q$, a triangle on a cross edge such as $ac$ would require both $ap$ and $cq$. No vertex outside $Q$ can then see both sides of the split $ab,cd$. A further external triangle avoiding both bases must use spokes directly or through opposite contacts. Two direct spokes cannot meet. In the mixed case only the outside tip of the direct spoke can lie in the other unit, so that tip sees both sides. For two opposite contacts their intersection is outside $Q$ and again sees both sides. Hence paying $ab,cd$ would suffice, a contradiction.
* For $p=q$, all six triangles through $p$ on $Q$ are external. A triangle contacting $Q$ must have this tip by comparison with an incident base. To conflict with all six while missing $Q$’s edges would require spokes indexed by a vertex cover of $Q$, hence at least three indices. Even two are impossible. Two direct spokes force an edge of $Q$. An opposite contact avoids both $p$ and the other vertices of $Q$. Two such opposite contacts for distinct spokes cannot meet because their distinct units already share $p$. With no attached spoke one can now enlarge $Q$, since all four spokes exist. With at least two attached spokes those two payments and the edge of $Q$ on the remaining two vertices meet all six triangles. This leaves exactly one attachment.

In each case the exhaustion of external triangles ensures that all other units are separate triangle components. This uses shared edges for triangle adjacency. It imposes no restriction on isolated edges.

## Avoidance and labels

Take $t$ outside the central graph $D$. The missing bases $tu,tv$ and distinct tips guarantee that $u,p,t,q,v$ are five distinct vertices. In any unit outside $D$, opposite marks could only be $up,vq$. They would give $pq$ in the unit and $tpq$ outside it. Such a triangle must be central, impossible with $t$ outside. Hence the unit optima can avoid all marks, subject to checking any additional edge used by a central packing.

For a five-clique with an attachment one may avoid the attachment edge and any single mark. If there are two other marks $up,vq$, the triangle $tpq$ forces $pq$ to be the attachment edge. The path $u,p,q,v$ extends to a four-cycle, giving the required two triangles by complementation. Together with the corrected missing-edge case this exhausts the five-vertex central graphs.

In the central four-clique suppose no mark touches $d$ inside $D$. A central face through $d$ needs only one attachment edge $e$. For that face to fail, $e$ must be marked or its unit must fail to avoid $e$ together with the marks there. Thus all three units would need a mark. A unit with just one mark needs $e$ itself or its opposite in a four-clique. Two single marks from the same page would have to meet at the sole common vertex of their units, forcing both to be the attachment edges. This would place the whole page inside $D$. Hence the distribution must be $2,1,1$, with each single meeting the double unit and therefore itself an attachment edge. If the double unit is at $ab$, the singles are $ac,bc$. The tips in the double unit must be $a,b$, forcing both partners to equal $c$. This proves Lemma 5.

I checked the last label count using the fact that each mark of the first page has exactly one endpoint in $L$, and each of the second exactly one in $H$. A vertex of $D$ in both links supplies only the complement of its label to an outside common vertex. An exclusive vertex has only one partner in its link.

1. Two common vertices of $D$ exhaust both links there and give complementary labels. With none common, all four vertices would have to supply different labels, but the vertex in the same link as $d$ cannot supply a mark joining it to $d$.
2. With just $d$ common, $d$ itself is the only possible supplier. With just $a$ common and $d$ exclusive, an exclusive supplier from the other link must use a page seeing both that supplier and $d$. Its label duplicates that of $a$, leaving at most three labels.
3. With just $a$ common and $d$ in neither link, the other two vertices must supply marks from opposite links. If $b$ supplies $bd$ in the first page, the second page cannot use $d$. The attachment at $ac$ sees no first-page mark and at most one second-page mark. Both $a,c$ belong to $H$, and a possible opposite in the attached four-clique has neither end in $H$ by bipartiteness. Thus neither edge can be a second-page mark. The central face $acd$ extends to an optimum packing.

Finally deleting two edges costs at most two cover units. The remaining packing number is at least $h-1$ by the joint assertion on proper subgraphs. Classification would give a clique collection of rank at least $h-1$. Once excluded, a pair meeting every maximum packing leaves packing number exactly $h-1$ and cover number exactly $2h-3$. This is analogous to [Shi’s two-deletion conclusion](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2491-L2498) for deletion of a triangle in a first failure. The present remainder has different hypotheses and the deduction here uses the rank bound.

## Independent finite check

I tested the mark avoidance claims on all three shapes of Lemma 2. For the first shape only the number of attached five-cliques matters up to permutation of $a,b,c$. Different attachments already share one vertex, so they cannot share another. For the second shape either attachment size is possible.

Each of the five positions in the path $u,p,t,q,v$ ranges over the component and one private symbol for an outside vertex. This retains all equality patterns because the five vertices are distinct. I rejected a base present in the component, $t$ in $D$, and any assignment with $pq$ in the component but one of $tp,tq$ outside it, since $tpq$ must then be a triangle of the same component. In the four-vertex case I tested precisely the remaining paths with no central mark at $d=3$. The enumeration relaxes other constraints on realizability and on the links. For each distinct internal mark set I checked by taking or skipping triangles that the maximum packing size of the component survives avoiding those marks.

Run this block with Python 3.9 or later and assertions enabled. It uses the standard library. I ran Python 3.13.5.

```sh
python3 -B - <<'PY'
from functools import cache
from itertools import combinations, product

def edge(i, j):
    return (min(i, j), max(i, j))
def clique(vertices):
    return set(combinations(sorted(vertices), 2))
@cache
def pack(F):
    if not F:
        return 0
    T = F[0]
    return max(pack(F[1:]), 1 + pack(tuple(U for U in F if U.isdisjoint(T))))

def test(d, sizes):
    V = set(range(d))
    E = clique(V)
    if not sizes:
        E.remove((3,4))
    for (i,j), size in zip([(0,1),(1,2),(0,2)], sizes):
        new = set(range(len(V), len(V) + size - 2))
        E |= clique({i,j} | new)
        V |= new
    F = tuple(frozenset(clique(T)) for T in combinations(V, 3) if clique(T) <= E)
    h = pack(F)
    count = 0
    retained = set()
    for u,p,t,q,v in product(*(V | {-i} for i in range(1,6))):
        if t in range(d) or len({u,p,t,q,v}) < 5:
            continue
        if edge(t,u) in E or edge(t,v) in E:
            continue
        if edge(p,q) in E and not {edge(t,p),edge(t,q)} <= E:
            continue
        marks = frozenset(E & {edge(u,p),edge(t,p),edge(t,q),edge(v,q)})
        if d == 4 and marks & {(0,3),(1,3),(2,3)}:
            continue
        count += 1
        retained.add(marks)
    for marks in retained:
        assert pack(tuple(T for T in F if T.isdisjoint(marks))) == h
    print(d, sizes, h, count, len(retained))
    pack.cache_clear()

test(5, [])
for k in (4,5):
    test(5, [k])
for k in range(4):
    test(4, [5]*k + [4]*(3-k))
PY
```

All assertions passed. Each row gives the central order, the attachment orders, the packing number, the number of retained path assignments and the number of distinct internal mark sets.

```text
5 [] 2 267 16
5 [4] 3 1537 103
5 [5] 4 2956 191
4 [4, 4, 4] 4 15161 334
4 [5, 4, 4] 5 25796 502
4 [5, 5, 4] 6 42595 729
4 [5, 5, 5] 7 68174 1030
```
