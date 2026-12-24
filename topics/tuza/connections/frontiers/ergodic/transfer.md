# Exact transfer through connected periodic strips

[Overview](README.md) · [Sources](sources.md) · Proposed proof, independent review pending

A bounded-degree graphing that can be cut into finite pieces at arbitrarily small cost is called hyperfinite. One might hope to prove Tuza first for these objects by finding local reductions away from a small boundary. The direction back to the finite problem already works for a narrow class with infinite connected components. In particular a sublinear error estimate there would suffice. Here is a direct construction and proof of both directions.

## Finite construction

Take any finite simple graph $F$ with at least one triangle and connected edge–triangle incidence graph. Choose one edge $e$ of $F$. Discard any isolated vertices. For $n\ge7$ take the square of an $n$-cycle, with vertices $u_i$ and edges

$$
h_i=u_i u_{i+1},\qquad k_i=u_i u_{i+2}
$$

where subscripts are cyclic. Call these edges the base edges. On each $h_i$ attach one new vertex adjacent to both ends. On each $k_i$ attach two distinct new vertices, each adjacent to both ends. For each such vertex, take two disjoint fresh copies of $F$, identifying the distinguished edge of the first with the first new spoke and that of the second with the second spoke. No further identifications occur. Write $S_n(F,e)$ for the resulting graph. Each cell $i$ has six copies of $F$. Its vertices can be assigned to the cell of their creation, with $u_i$ assigned to cell $i$.

The base triangles are exactly the consecutive triples. In fact the cyclic gaps between three pairwise adjacent vertices must all be at most two except possibly a gap of at least $n-2$. The former alone is impossible for $n\ge7$. The latter forces the other two gaps to be one. The only additional triangles outside copies of $F$ are the three attached triangles per cell, each containing its base edge. Indeed every private vertex of a copy has all neighbors in that copy and the edge between its two attachment vertices already belongs to it. The remaining graph is the square cycle with independent vertices of degree two attached on the indicated edges.

Thus the incidence graph is connected. Its base triangles share the $h_i$, and the three attachments join all copies each via its distinguished edge. Each base edge belongs to exactly three triangles. Edge multiplicity in triangles within a copy increases by one on its distinguished edge and stays unchanged elsewhere. If $b$ is the maximum book number of $F$, the new maximum is at most $\max(3,b+1)$. For fixed $F$ all graph degrees are uniformly bounded in $n$ because each vertex touches only a bounded number of copies. Write $m=|E(F)|$. The strip has $(6m+2)n$ edges. In particular the total size grows linearly with $n$.

Every cover must cover each of the $6n$ copies internally, since its triangles have no other edges. Every packing uses at most $\nu(F)$ triangles per copy, and every other packed triangle uses a distinct base edge. Hence

$$
\tau(S_n)\ge6n\tau(F),\qquad \nu(S_n)\le6n\nu(F)+2n.
$$

Consequently if $F$ violates Tuza, integer sizes imply

$$
\tau(S_n)-2\nu(S_n)\ge n\big(6(\tau(F)-2\nu(F))-4\big)\ge2n.
$$

Any finite counterexample contains an incidence component that is itself a counterexample, by additivity. Retain just that component's edges. A triangle containing one of them belongs wholly to that component. Therefore the finite conjecture is equivalent to

$$
\limsup_{n\to\infty}\frac{\tau(S_n(F,e))-2\nu(S_n(F,e))}{n}\le0
$$

for every fixed $F,e$ as above. The forward implication simply applies the finite conjecture to the strips. The reverse implication needs neither a uniform rate in $F$ nor a uniform degree bound across cell choices. The strips are hyperfinite as a sequence for fixed $F$ because deleting a bounded number of edges per cut between cells separates all but bounded-size consecutive intervals.

## Measurable version

Use the same arrangement on the integer line. A concrete probability-preserving model replaces the cell index by $x$ in an atomless probability space, and the index shift by an invertible ergodic measure-preserving transformation $T$ with infinite orbits almost everywhere. It suffices throughout to take the dyadic adding machine. This is addition of one on infinite binary strings with the least significant bit first and independent fair digits. Every partition by the first $j$ digits is cyclically permuted, giving measure preservation and absence of finite orbits. An invariant set has equal conditional probability on all cells of each such partition. Taking the limit as $j\to\infty$ proves ergodicity.

For precision, take separate copies of this probability space, one per vertex type in a cell. Each indicated adjacency is between $(x,a)$ and $(T^\ell x,b)$ for a fixed shift and pair of types, with $|\ell|\le2$. With uniform weight on types this defines a graphing. The incidence graphing uses the analogous point and block types. The collection of incident edges and triangles over each orbit is exactly the infinite strip, by the same triangle classification. All components of the incidence graphing are infinite and connected, and every saturated measurable set corresponds to a shift-invariant set, hence has measure zero or one. For the adding machine both graphings are hyperfinite. Cut between residues $2^j-1$ and $0$ modulo $2^j$, deleting all links crossing those boundaries. The cost is $O_F(2^{-j})$ in edge measure, and components then use at most $2^j$ consecutive cells.

Define $\tau_{\mathrm{meas}}$ as the infimum expected number of bought **edge types per cell** over measurable covers and $\nu_{\mathrm{meas}}$ as the supremum expected number of selected **triangle types per cell** over measurable packings. Legality is required almost everywhere and hence throughout almost every orbit after taking a countable union of null sets. Every type is counted once, using the start index $i$ for each base triangle and for every attachment or copy on $h_i$ or $k_i$. This uses counting per cell on both sides, equivalent to multiplying point and block measures by the same overall constant on the incidence graphing.

A failure $F$ gives

$$
\tau_{\mathrm{meas}}\ge6\tau(F),\qquad
\nu_{\mathrm{meas}}\le6\nu(F)+2.
$$

For the packing inequality charge each selected base triangle to $k_i$ and each selected attached triangle to its base edge. These charges are disjoint and stay in one cell. Thus the measurable inequality for every adding-machine strip implies the original finite conjecture.

Conversely suppose the finite conjecture holds. Cut an adding-machine strip into intervals of $L=2^j$ cells. Keep precisely the $h_i,k_i$ internal to each interval, with all their attached vertices and copies. Each surviving finite piece has the same isomorphism type. Select a minimum cover and a maximum packing in that piece, using the same choices at every translate. This is measurable since it depends only on the cell types and the residues modulo $L$. Keep the packing. For the cover also buy all discarded edges. For $L\ge4$ there are at most three discarded base edges per interval, one $h$ and two $k$, and at most ten discarded copies, so the additional cost per cell is at most $(3+10m)/L$. A triangle surviving edge deletion lies inside a single piece. The finite conjecture on that piece consequently gives

$$
\tau_{\mathrm{meas}}\le 2\nu_{\mathrm{meas}}+\frac{3+10m}{L}.
$$

Letting $j$ grow proves the converse. This proof only uses the adding-machine model for the exact equivalence. The preceding failure implication also works for any ergodic free shift.

## What this does and does not reduce

The loss from connecting copies is explicit and strictly below the amplified integer gap. One may therefore replace a counterexample by a connected example even in this restricted asymptotic setting. This is not a proof in that setting. In particular the finite graph inside a single cell can be large and complicated. No uniform separator theorem for arbitrary graphs is assumed.

In comparison with a disjoint union, the entire incidence graph here has one connected component in the finite construction and no finite components in the measurable construction. The method remains separate from dense amplification by superimposing many induced copies. No graph removal lemma or dense graph limit estimate is used.

## The precise marked information that suffices

One can express both normalized optima using just **radius one** if all globally attainable marks are retained. This gives a complementary exact limit statement. For a graph with at least one edge let $N$ count points and blocks together. Sample a uniform incidence node. Let $\mathcal L$ be the set of laws of its rooted radius-one ball as a binary marking of **all** nodes varies. The law includes the point/block distinction. For a marked ball define two scores $c,p$. At a point write $a$ for its own mark and $s$ for the number of marked block neighbors, and set

$$
c=a,\qquad p=-\max(0,s-1).
$$

At a block write $b$ for its own mark and $t$ for the number of marked point neighbors, and set

$$
c=\mathbf1_{\lbrace t=0\rbrace},\qquad p=b.
$$

Then

$$
\frac{\tau}{N}=\min_{\lambda\in\mathcal L}\mathbb E_\lambda c,\qquad
\frac{\nu}{N}=\max_{\lambda\in\mathcal L}\mathbb E_\lambda p.
$$

Indeed mark points as purchases and buy one more incident point for each uncovered block. This converts the initial purchases to a cover at a cost at most the sum of $c$. Conversely a minimum cover has exactly its cost as score. For the packing, at each point independently designate all but one of its marked incident blocks for deletion if it has any. Delete the union of the designations. The result is a packing with at least the sum of $p$ members, and a maximum packing attains equality.

In a sequence with incidence degree bounded by a fixed $D$, there are only finitely many possible marked radius-one balls. Take Hausdorff distance between the sets $\mathcal L$ using total variation on probability laws. For two sets within distance $\eta$, the minima of the $c$ expectations differ by at most $\eta$ and the maxima of the $p$ expectations by at most $D\eta$ for $D\ge1$. This follows from the ranges of the functions. Every sequence has a subsequence for which the sets converge to a nonempty compact set $K$. For example, choose successively finer finite nets of the compact probability simplex, pass to subsequences on which the net balls intersecting the sets are fixed at each resolution, and take a diagonal subsequence. The resulting sets are Hausdorff Cauchy and their limit is the set of subsequential limits of chosen laws.

Thus Tuza is equivalent to

$$
\min_{\lambda\in K}\mathbb E_\lambda c\le2\max_{\lambda\in K}\mathbb E_\lambda p
$$

for every such limit along connected incidence graphs of growing order and uniformly bounded degree, allowing the degree bound to depend on the sequence. Necessity follows by continuity. For sufficiency, if there is a finite failure take its strips. The bound on their incidence degrees is uniform and $N$ is a fixed positive constant times $n$. The normalized gap stays positive, contradicting the displayed limit inequality on any convergent subsequence. This uses only the first neighborhood of a uniform root, but the full attainable marking set is essential to the identities. The [two lifts](twins.md) rule out dropping all marks, and the [local marking obstruction](local.md) rules out restricting to local independent-label factors in the general case.
