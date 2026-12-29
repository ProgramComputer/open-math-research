# Independent review of the vertex-cut transfer

29 December 2026 UTC. Agent-assisted mathematical and computational review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I did not develop the proposed proof. I reviewed two earlier sufficient conditions separately. No Lean or Rocq proof was supplied or checked.

**Verdict.** Pass for [the theorem](obstructions/exposed-cut.md), draft SHA-256 prefix a7a5b08a2421d42f before link and display edits. The two exchanges guarantee at least two choices of *positions* along each path. Hall's argument then gives enough distinct column legs even if all selected labels are used. I found no gap in the separator count, the construction of the packing, or the final cover.

## Exact scope

The [AI Math Experiments question, “Proposed stronger transfer”](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17) asks for $`\tau(F+xU)\le 2\nu(F)`$ when $`M`$ is an exterior matching, $`\nu(F-M)=\nu(F)`$ and every head edge occurs in every maximum packing of $`F-M`$.

Here $`K=(F-M)+xU`$ has packing number $`q=\nu(F-M)=\nu(F)`$. This implies the compulsory-edge condition for every maximum packing of $`F-M`$ because a missing edge would give another triangle through $`x`$. The proof requires a chosen maximum packing with two heads in each triangle, triangle-free heads and independence of the set $`A`$ of heads on ordinary contacts. There is no assumption on $`\nu(F+xU)`$ or maximality of $`M`$. These extra hypotheses restrict the result to a class of the stronger transfer. The unrestricted question and Tuza's conjecture remain open in this work.

## Reconstruction

### Why every path has two or more arcs

All head edges are distinct bases of the chosen packing. All exterior edges are unused, which rules out wholly exterior triangles in $`F`$. Both legs of each ordinary contact are packed. Two free legs give an augmentation directly, while one free leg permits replacing its owner in $`K`$ by the ordinary contact and the owner's triangle through $`x`$.

Consider an ordinary contact $`aRS`$ with owners $`abR,ahS`$. If $`abT`$ has free $`aT`$, then $`T`$ differs from $`R,S`$. Deleting the two owners frees the edges needed for $`aRS,xah,abT`$ except possibly $`bT`$. An owner $`bdT`$ of that leg can move to $`xbd`$. Base uniqueness gives $`d\ne a`$ and triangle-freeness gives $`d\ne h`$. The net gain in $`K`$ is one. This proves $`P\cap N=\varnothing`$.

Now suppose the alternate $`abT`$ reaches $`acT`$ on a forbidden base $`ac`$, witnessed by free $`aV`$ in $`acV`$. The first exchange ensures the forbidden base differs from both required bases. Thus $`R,S,T`$ are distinct, as are $`b,h,c`$. The free leg forces $`V`$ to be a fourth tip. After removing $`abR,ahS,acT`$, take $`aRS,xah,abT,acV`$. The only possible remaining collisions are on $`bT,cV`$. Their auxiliary owners, when present, have bases $`bd,ce`$. Each other endpoint avoids $`a`$ by base uniqueness and all three of $`b,h,c`$ by simplicity and triangle-freeness. If one or both legs are free, simply move each existing auxiliary owner through $`x`$. If both owners exist and $`d\ne e`$, their two pairs of spokes are disjoint. When $`d=e`$, use $`xbd,cdT`$ instead. At $`T`$ the latter uses the two freed legs $`cT,dT`$, disjoint from $`aT,bT`$. This covers all auxiliary cases and again gains one. Hence no arc goes directly from $`P`$ to $`N`$.

### Separator and exceptions

Allowing both endpoints in the separator is essential. With $`b`$ row bases, a split-vertex flow network with capacity one on each internal arc and capacity $`b+1`$ on all other arcs has a cut of capacity at most $`b`$. Every minimum cut therefore consists of internal arcs and corresponds to deleting bases, including possible sources and sinks. Integral flow gives $`|C|`$ paths with disjoint vertices, including endpoints. Trim each path at its first forbidden base and then start at the last required base before it. The two exclusions proved above ensure at least two arcs remain. Trimming preserves disjointness.

Reinserting all required bases into the switch set $`S`$ cannot add a forbidden one. For every exposed terminal-to-base incidence the supplying base in $`S`$ has an arc to the terminal's native base outside $`S`$. If neither endpoint belongs to $`C`$, reachability of the tail in the deleted graph implies reachability of the head. Matched arcs have distinct tails by the incidence matching and distinct heads because an owner has at most one row leg. No tail equals any head. Consequently these arcs use disjoint members of $`C`$. This gives the claimed upper bound for the number $`r`$ of exceptions, even if a deleted base was an endpoint.

### First lift

* A selected label with a designated contact gives exactly that contact. Any terminal originally assigned to the label contributes no owner. This is safe even if its supplying contact touched a second terminal or an available leg.
* Every remaining selected contact taken literally has no terminal. Selected head contacts have distinct heads. A private contact cannot use an ordinary leg because every such leg is available. A designated contact has a column head, outside $`A`$. All selected labels are distinct, and those in $`M`$ have disjoint endpoints. These facts exclude all contact collisions.
* A remaining terminal matched to a label has unexposed tip. Otherwise the unique matching edge there would have a designated contact and would already have been processed. Terminals matched to bases at exposed tips were set aside. Consequently every inserted terminal owner has unexposed tip and retained base. Its row leg is free by terminal priority, and its column leg is safe because any contact on that column would expose the tip. Native terminal owners are distinct members of the chosen packing.

This yields $`m-r`$ disjoint triangles from an incidence matching of size $`m`$. It uses no bases except retained bases native at unexposed tips.

### Second matching

For a trimmed path, each vertex after the start has a native tip that is exposed by its incoming arc. Its row leg is inactive because it lies outside $`P`$. It is untouched by the first lift. Ordinary contacts cannot use it, a kept matching contact there uses a column, and no first-lift terminal owner has an exposed tip. Both base choices at the slot are vertices of that path. The initial vertex is required and every subsequent vertex has exposed native tip. Thus no choice conflicts with a base in the first lift. This argument does not require the paths to use the particular arcs counted as exceptions.

At each exposed tip the first lift occupies at most one column leg. Take **any** $`p`$ paths. They give at least $`2p`$ distinct slots since paths are vertex-disjoint and every base has one native owner. For $`k`$ slots at one tip the $`k`$ native columns are distinct. If $`k\ge2`$, at least $`k-1\ge k/2`$ survive. For $`k=1`$ the alternate column differs from the native one, so at least one survives even if the alternate was originally unpacked. Column legs from different tips are distinct edges. The union of the neighbors therefore has size at least $`p`$. This verifies Hall's condition for every subfamily.

Take the witness for each matched path and column leg. Slot row legs are distinct by the original packing and cannot equal any column leg. An internal base might occur in two consecutive slot menus of one path, but only one triangle is chosen from that path. Paths share no base. Thus all $`|C|`$ additional triangles are mutually disjoint and disjoint from the first lift. We obtain

$$
m\le m-r+|C|\le \nu(F)=q.
$$

The empty cut and empty packing cases also satisfy the argument.

### Purchases

After applying König's theorem, replace private vertices by their sole neighboring labels. The selected switched bases must be purchased as well as selected spokes, terminals and labels. The additional owner budget buys every available row leg at each selected row. This pays a contact assigned to its head if its label is absent. A terminal incidence either pays directly for its terminal or pays its right vertex. An omitted base must have a selected row head. Its page through $`x`$ and all available-leg pages are paid, and every remaining page has a terminal incidence. This exhausts all triangle types and costs at most $`2q`$.

## Tight finite check

I used the [two-copy construction](forests/six.md) with $`D`$ a single edge. Index the four rows by $`0,1,2,3`$. Write $`\oplus`$ for bitwise exclusive or. Partners have indices $`i\oplus1`$ and same-copy neighbors have indices $`i\oplus2`$. In row $`i`$ the exposed path is

$$
a_i b_{i\oplus1}\longrightarrow a_i b_i\longrightarrow a_i b_{i\oplus2}.
$$

The other required bases are isolated in the digraph. Each path has exactly two slots. The four paths give two slots at each of four tips, where the two native and alternate column pairs are reversed. Selecting all four matching labels leaves exactly four column legs for the four paths. Thus the two-slots-per-path bound and the final Hall inequality are both tight.

The checker below reconstructs triangles from edges. It computes $`\nu(F)=20`$ by deleting a triangle or using it and removing its conflicts. The twenty owners avoid $`M`$. In $`K`$ every triangle uses one row, and the two partner pairs each have maximum packing size ten by the same recurrence. This proves the three rank equalities. The exposed digraph gives $`3^4=81`$ minimum separators and sixteen switch sets. Each gives four disjoint crossing incidences. The four ordinary labels each have a separate head vertex, and each of the four matching labels has two private contacts. Hence a matching of size twelve sets aside four incidences, attaining the cut bound.

For each of sixteen designations of the four column contacts, there are exactly two assignments of columns to paths. The script checks both resulting packings. The normalized minimum incidence covers select the four matching labels and one endpoint of each ordinary or crossing incidence. It tests all $`16\cdot 2^8=4096`$ resulting purchase choices on all triangles of $`F+xU`$.

Use Python 3.10 or newer with assertions enabled. I ran Python 3.13.5 in the directory containing this review.

~~~sh
sed -n '/^~~~python$/,/^~~~$/p' menger-review.md | sed '1d;$d' | python3 -B
~~~

Expected output gives the triangle counts in $`F,K,F+xU`$, the number of switch sets, the total number of path assignments across all contact choices and the distinct cover costs.

~~~text
44 56 64 16 32 [28, 29, 30, 31, 32]
~~~

~~~python
from functools import cache
from itertools import combinations, product

def edge(a,b):
    return tuple(sorted((a,b)))

def E(t):
    return set(combinations(sorted(t),2))

def faces(g):
    return [t for t in combinations(sorted(set().union(*g)),3) if E(t)<=g]

def rank(ts):
    # A packing omits the first triangle or uses it and drops its neighbors.
    f = list(map(E,ts))
    clash = [sum(1<<j for j,u in enumerate(f) if t&u) for t in f]
    @cache
    def solve(m):
        if not m:
            return 0
        i = (m & -m).bit_length()-1
        return max(solve(m^(1<<i)), 1+solve(m & ~clash[i]))
    result = solve((1<<len(f))-1)
    return result

I = range(4)
def names(s):
    return [s+str(i) for i in I]

a,b,h,r,s,v = map(names, "abhRSV")
T = ["T"+str(i//2) for i in I]
W = ["W"+str(i%2) for i in I]
tips = sorted(set(T+W))
U = set(a+b+h)
M = {edge(t,"Z"+t) for t in tips}
native, path, ordinary = {}, [], []
for i in I:
    path.append([(a[i],b[i^1]),(a[i],b[i]),(a[i],b[i^2])])
    for col,tip in [(b[i^1],r[i]), (h[i],s[i]), (b[i],T[i]),
                    (b[i^2],W[i]), (b[i^3],v[i^1])]:
        native[a[i],col] = tip
    ordinary.append((a[i],r[i],s[i]))
packed = set().union(*(E((*z,t)) for z,t in native.items()))
assert len(packed) == 3*len(native) == 60
F = packed | M | {edge(r[i],s[i]) for i in I} | {edge(a[i],v[i]) for i in I}
F |= {edge(c,"Z"+t) for (u,c),t in native.items() if t in tips}
X = {edge("x",u) for u in U}
old,K,G = map(faces,(F,(F-M)|X,F|X))
assert rank(old) == 20 and all(len(set(t)&set(a))==1 for t in K)
assert [rank([t for t in K if set(t)&set(a[i:i+2])]) for i in (0,2)] == [10,10]
exterior = set().union(*F)-U
contact = [t for t in old if len(set(t)&U)==1]
assert set(map(frozenset,contact)) == set(map(frozenset,ordinary)) | {
    frozenset((c,t,"Z"+t)) for (u,c),t in native.items() if t in tips}
P = {z for z,t in native.items() if t in r+s}
N = {z for z in native if any(E((*z,t)) <= F and edge(z[0],t) not in packed
                              for t in exterior)}
arc = {(z,w) for z in native for w,t in native.items() if t in tips and
       z[0]==w[0] and z!=w and E((*z,t))<=F}
assert N == {p[-1] for p in path}
assert arc == {(u,v) for p in path for u,v in zip(p,p[1:])}
assert len(set().union(*path)) == 12 and {p[0] for p in path} <= P
switches = set()
for choices in product(*path):
    C = set(choices)
    live = P-C
    for _ in range(2):
        live |= {w for z,w in arc if z in live and w not in C}
    assert not live & N
    switches.add(frozenset(P|live))
assert len(switches) == 16

# The column stage depends only on the four fixed contacts.
count = 0
for mark in product(*[[c for (u,c),t in native.items() if t==tip] for tip in tips]):
    first = ordinary + [(c,t,"Z"+t) for c,t in zip(mark,tips)]
    taken = set().union(*(E(f) for f in first))
    opts = [[(*z,native[w]) for u,w in zip(p,p[1:]) for z in (u,w)
             if not E((*z,native[w])) & taken] for p in path]
    assert len({(c,t) for group in opts for _,c,t in group})==4
    ok = 0
    for assignment in product(*opts):
        if len({(c,t) for _,c,t in assignment})==4:
            used = taken | set().union(*(E(f) for f in assignment))
            assert used <= F and len(used)==36
            ok += 1
    assert ok == 2
    count += ok

costs = set()
for S in switches:
    cross = [(z,w) for z,w in arc if z in S and w not in S]
    assert len(cross) == 4 and len(set().union(*cross))==8
    buy = [(edge("x",u),edge(t,l)) for u,t,l in ordinary]
    buy += [(edge(w[0],native[w]),edge(*z)) for z,w in cross]
    for picks in product(*buy):
        cover = set(picks)|M
        cover |= {edge(u,t) if (u,c) in S and edge("x",u) in picks else
                  edge(u,c) for (u,c),t in native.items()}
        assert all(cover & E(tr) for tr in G)
        costs.add(len(cover))
print(len(old),len(K),len(G),len(switches),count,sorted(costs))
~~~
