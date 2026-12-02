# A seven-vertex block missing a four-cycle

**Theorem.** Let a finite simple graph contain an induced seven-vertex block $J$ whose four missing edges form a cycle. Write $C$ for its three vertices adjacent to every other vertex of $J$. Suppose each vertex of $C$ has degree at most eleven in the ambient graph and each edge incident with $C$ belongs to at most five triangles. Then the graph has a nonempty packing–covering edge reduction.

In particular, in an edge-minimal counterexample to Tuza’s inequality under maximum degree eleven and book number five, the five common neighbors of an edge in five triangles cannot induce the graph obtained from $K_5$ by deleting the four edges of a cycle. It consists of a vertex joined to two independent edges. Adjoining the endpoints to this common graph gives $J$. This eliminates one of the five six-edge possibilities left by the [six-edge bound](../three-missing/README.md). The full book-five class and the original conjecture remain open. **Lean or Rocq verification is ⬜ None.** [Tuza’s original statement](https://doi.org/10.1007/BF01787705) · [Puleo’s reduction lemma](https://doi.org/10.1016/j.ejc.2015.03.006) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

## Geometry at the three centers

The other four vertices of $J$ are tips numbered $0,1,2,3$ in cyclic order around the missing edges. The two present tip edges are $02$ and $13$. For $i\in C$ let $W_i=N(i)\setminus V(J)$ and $D_i=G[W_i]$. The $W_i$ are pairwise disjoint because a pair of centers already has five common neighbors in $J$. Each $W_i$ contains at most five vertices. A center–tip edge has three common neighbors in $J$, namely the other two centers and the opposite tip. Thus at center $i$ each tip $b$ has a parent set $P_b=N(b)\cap W_i$ of size at most two.

A reduction consists of a nonempty set of marked edges, a triangle packing $S$ and a set of selected edges $X$. It requires $|X|\leq2|S|$, every spent unmarked edge to be selected, and every triangle on a marked edge to meet $X$. Removing the marked and selected edges then permits a packing in the remainder to extend by $S$ and a triangle cover to extend by $X$. A spoke in no triangle reduces on its own. For a spoke in just one triangle, mark the spoke, pack that triangle and select its other two edges. Thus actual exterior spokes can be assumed to belong to at least two triangles.

## What can be packed after fixing the core

Mark all fifteen block edges incident with a center. A core template specifies a packing $S_0$ of block triangles and selected edges $X_0$ covering all block triangles. Every spent edge between tips must belong to $X_0$. The starting deficit is $|X_0|-2|S_0|$. At each center let $F$ be the tips whose spokes are free of $S_0$, and $B$ the tips whose spokes are unselected in $X_0$.

The additional move is to pack $bpq$ when $p,q$ are the two parents of $b$ and $pq\in E(D_i)$. Select $bp,bq,pq$. This uses no center spoke and costs one in the deficit. Both exterior contacts at $b$ now meet a selected edge. Several such triangles can be chosen provided their private edges $pq$ are distinct. Remove the selected contact pairs and private edges from the remaining calculation. They are still present and covered in the ambient graph.

Next match some free tips to distinct remaining parents. For each matched pair $bp$, pack $ibp$ and select $bp$. Let $T$ be the set of parents used by this matching. For every $b\in B$, require a selected center spoke to each remaining parent of $b$ except the parent used by its matched contact, if any. Write $Q$ for the union of those required parents.

If all exterior spokes at $i$ are marked, choose in the remaining private graph an edge-disjoint triangle packing $A$, a matching $M$ outside $E(A)$ avoiding $T$, and a vertex set $V\supseteq Q$ meeting the private edges outside $M\cup E(A)$. Pack $A$ and all triangles coning $M$ to $i$. Select the edges of $A$, the edges of $M$ and the spokes to $V$. If the exterior spokes are left unmarked, select the spokes to $T\cup Q$, pack triangles through $i$ on a maximum matching in the remaining private graph induced by $Q\setminus T$, and select the matching edges.

For $h$ initially packed tip–two-parent triangles these two choices cost respectively

$$
h-|T|+|A|+|V|-|M|,\qquad h-|T|+|T\cup Q|-\nu_m(D'[Q\setminus T]),
$$

where $D'$ is the remaining private graph and $\nu_m$ its matching number. Minimize over all the choices to obtain $c_i(F,B)$.

**Ambient extension.** Within a site, deleting the initially selected edges from the rest of the calculation prevents a second use of a packed edge. Distinct matched tips and parents prevent reuse of a center spoke. Across sites the only shared vertices outside $C$ are tips, and no site packs a tip–tip edge. Every triangle on a marked core edge is interior or is a contact triangle already covered by $X_0$, by a selected tip–parent edge, or by a required spoke. A triangle on a marked exterior spoke with two exterior vertices meets a private edge selected in the first step or is covered by the full-star choice. An edge between different $W_i$ cannot be in a triangle with a center. All spent unmarked edges are selected. Thus one template satisfying the following inequality yields a valid reduction on the actual graph.

$$
|X_0|-2|S_0|+\sum_{i\in C}c_i(F_i,B_i)\leq0.
$$

## Covering all triples of site graphs

Pad each exterior graph to five positions with isolated positions belonging to no parent set. An exterior position $p$ sees exactly $d_{D_i}(p)+|\{b:p\in P_b\}|$ triangles on its spoke to $i$. This sum is zero for a padded position and between two and five for every actual one. Padding contributes no triangle or matching edge. Enumerating the five-vertex graphs and all allowable contact sets up to permutations of positions and the eight symmetries of the tips gives 42,684 types. For 25,904, an ordinary link matching reduces the single center. For 5,695 more, packing triangles inside the link as well gives a single-center reduction.

For each of the remaining 11,085 types compute its 256 costs, indexed by the two four-bit sets $F,B$. Include all eight tip labelings. For every labelled vector $v$ the [domination data](certificates/dominators.txt) specify a [bounding vector](certificates/maximal-sites.txt) with entries at least those of $v$ on all coordinates. The verifier checks each inequality. This leaves 14,643 bounding vectors. Every actual triple is bounded by an ordered triple of these vectors. Some triples may be incompatible in a graph, which can only enlarge the domain of the proof.

The decision certificate partitions products of three sets of these vectors. Start with the full product. At a node choose one of the [1,181 core templates](certificates/cores.json). If its initial deficit plus the maximum cost at its coordinate in each of the three sets is nonpositive, it works for the entire product. Otherwise split each set by the value at this coordinate. For a child with nonpositive resulting deficit the same template works; every child with positive deficit has a further recorded decision. The centers are interchangeable, so the verifier can sort the three set identifiers and relabel the template accordingly. The tips retain one common labelling. Each recursive step strictly decreases the sum of the three set sizes.

The [group restrictions](certificates/groups.json) and [decisions](certificates/decisions.json) cover all $14{,}643^3=3{,}139{,}714{,}705{,}707$ ordered triples using 3,347 nodes, including 2,063 direct leaves. The maximum recursion depth is thirteen. The verifier checks every child with positive deficit and every leaf budget. It also decomposes each stored packing edge mask into triangles, checks every selected cover, and derives the true boundary coordinates. The existence of these positive certificates suffices independently of the strategy that discovered them.

## Reproduce

Run from this directory with Python 3.10 or later and a C++20 compiler.

```sh
python3 verify.py
```

The [driver](verify.py) generates the sites, checks the bounding inequalities and validates the complete decision tree. The [local evaluator](site-cost.cpp) computes the augmented costs. It compiles in a temporary directory and the default replay is read-only. [Recorded result](results.json)

Two independent agent-assisted reviews reconstructed the exterior domain and checked the adaptive transfer. The [verification record](verification.md) gives the commands, counts, and regression results. [Exterior-domain review](review-sites/README.md) · [Adaptive-transfer review](review-transfer/README.md)
