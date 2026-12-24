# Triangle packing in powers of paths and their perturbations

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Proposed argument.** Independent review is pending. Lean and Rocq coverage is ⬜ None. No priority claim.

Write $B(n,k)$ for the graph on $0,\ldots,n-1$ joining pairs at distance at most $k$, where $1\le k\lt n$. This is the power of a path with exponent $k$. Write $\nu$ for the maximum number of pairwise edge-disjoint triangles and $\tau$ for the minimum number of edges meeting every triangle.

1. Every $B(n,k)$ satisfies $\tau\le2\nu$.
2. Suppose $H$ is the union of edge-disjoint copies of $B(n_i,k_i)$, with arbitrary vertex overlap and $k_i\ge64$. Isolated vertices are allowed. Delete $D$ edges from $H$ and add $A$ edges outside $H$, with no restriction on locations. The resulting simple graph satisfies $\tau\le2\nu$ if

$$
A+3D\le\frac1{96}\sum_i n_i k_i.
$$

A sharper computable budget below approaches $nk/3$ for one block as $k\to\infty$ and $n/k\to\infty$. Cross-block triangles need no localization argument.

## Two integer packing bounds

Write $m=kn-k(k+1)/2$ and $t=(n-k)\binom{k}{2}+\binom{k}{3}$ for the numbers of edges and triangles. A triangle is counted at its leftmost vertex by choosing two of its forward neighbors.

First, color each triangle by its label sum modulo $n$. Triangles with a common edge and the same color have identical third vertices. The largest color class gives a packing of size at least $\lceil t/n\rceil$.

Second, choose the largest $q\ge0$ such that $3q+h\le k$, where $h=0$ for $q$ congruent to 0 or 1 modulo 4 and $h=1$ otherwise. For positive $q$, [Francetić and Mendelsohn, Math. Slovaca 59 (2009), Definitions 2.3–2.5 and Theorem 2.6, pp. 41–42](https://doi.org/10.2478/s12175-008-0110-3) give the Skolem and hooked Skolem existence theorem. It supplies pairs $(a_i,b_i)$ with $b_i-a_i=i$ for $1\le i\le q$. They partition $1,\ldots,2q$ in the ordinary case. In the hooked case replace $2q$ by $2q+1$. The case $q=0$ uses no pairs.

The triples of lengths $(i,q+a_i,q+b_i)$ thus contain disjoint entries, all at most $k$. In each triple $(u,v,w)$ we have $u+v=w$. Take all triangles $(x,x+u,x+w)$ for $0\le x\lt n-w$. Each edge length specifies its triple and its role within the triangle. Its left endpoint determines $x$, so the triangles are edge-disjoint. The sum of the longest lengths is half the sum of all entries. Thus

$$
\nu\ge P(n,k)=\max\left\lbrace \left\lceil\frac tn\right\rceil, qn-\frac{3q(3q+1)+2h}{4}\right\rbrace.
$$

## Margin for large radii

Put $r=n/k$. We claim $2P-m/2\ge nk/192$ for $k\ge64$.

For $1\le r\le8/5$ the first bound gives

$$
2t/n-m/2=k^2\left(5/4-2/(3r)-r/2\right)-3k/4+2k/(3n).
$$

The expression in parentheses is concave with endpoint values $1/12$ and $1/30$. Hence the right side is at least $k^2/30-3k/4\ge k^2/120\ge nk/192$.

For $r\ge8/5$ write $d=k-3q$. Then $0\le d\le3$ since $\lfloor(k-1)/3\rfloor$ is admissible. The second bound gives

$$
2P-m/2\ge(k-4d)n/6-k^2/4+(d-1/4)k-d(d-1)/2-h.
$$

At $n=8k/5$ this is at least $k^2/60-9k/20-4\ge k^2/120$ for $k\ge64$ (divide by $k^2$ and check 64). Its slope in $n$ is at least $(k-12)/6\ge k/192$. This proves the claim.

Choose a packing per block. Their union is a packing since the blocks are edge-disjoint. Each deletion loses at most one packed triangle. Independently assign all vertices fair binary colors and take every monochromatic edge. Every triangle contains such an edge and the expected cost is half the new edge count. Some actual cut thus gives

$$
2\nu-\tau\ge\tfrac12\left(\sum_i(4P(n_i,k_i)-m_i)-3D-A\right).
$$

This gives both the advertised budget and the sharper budget $\sum_i(4P-m_i)$, valid at arbitrary radii. For a single block, $q=k/3+O(1)$ yields $4P-m\ge nk/3-O(n+k^2)$.

## Small radii

Radius one has no triangles. For $2\le k\le63$, the parity cut has $C=\sum_{2\mid j,\ 1\le j\le k}(n-j)$ monochromatic edges. At $k=6$ also try the periodic coloring 00001111 averaged over its eight shifts. Distance $j$ gets equal colors in $2|4-j|$ shifts. Round the expected cost down since some integer cost is at most the mean.

For four radii allow an extra packing. Take every translate of the distinct-length triples in the table. Additionally take triangles with lengths $(a,a,2a)$, choosing at least $\lceil(n-2a)/2\rceil$ translates. Two starts conflict precisely at difference $a$, so a larger side of the bipartition by $\lfloor x/a\rfloor$ modulo two suffices. The lengths $a,2a$ do not occur in the other triples of the row.

| Radius | Distinct-length triples | $a$ |
|---|---|---|
| 2 | none | 1 |
| 6 | $(1,5,6)$ | 2 |
| 8 or 9 | $(1,6,7),(2,3,5)$ | 4 |

Run `python3 check.py` with Python 3.8 or later and assertions enabled. Expected output is `PASS 5859 finite pairs, 62 affine tails`. The [checker](check.py) compares the best bounds at every $k+1\le n\lt 128$. For $n\ge128$ it checks the value at 128 and the slope of an affine lower bound on twice the packing against an affine cover bound. It drops ceiling gains, uses the special packing in the four indicated cases and the Skolem packing elsewhere. It uses the periodic cover for radius six and parity elsewhere. The checker verifies only this finite arithmetic. The existence theorem and reductions above are mathematical inputs.

## Geometry, limits and related work

These graphs are unit interval graphs, represented by intervals $[i,i+k]$. [Bonamy et al., DMTCS 24 (2022), introduction and Theorem 2](https://doi.org/10.46298/dmtcs.7660) discuss mixed unit interval and co-chain graphs. [Chahua and Gutiérrez, arXiv:2211.07766](https://arxiv.org/abs/2211.07766) treat co-chain graphs with both clique sizes even. If $n\le2(k+1)$, a split into consecutive cliques of sizes at most $k+1$ gives nested cross-neighborhoods, so previous results apply when size hypotheses hold. If $n\gt 2(k+1)$ no two cliques cover the vertices. Radii at most five overlap prior maximum-degree-ten results in #343. The full conjecture of [Tuza (1990)](https://doi.org/10.1007/BF01787705) and general unit interval graphs are not settled here.

An obstruction to one universal geometric ordering proof is exact. For $K_n$ let a subfamily of triangles have the full cover number $m-\lfloor n^2/4\rfloor$ (Mantel). For each edge $e$, every larger shore of a balanced bipartition containing $e$ must omit some third vertex of a selected triangle through $e$. Otherwise the cut edges together with $e$ contain no selected triangle, contradicting the cover number. Hence each edge needs at least $\lceil n/2\rceil-1$ pages. From $n=9$ this requires more than $m$ selected triples. In any linear order of the $m$ edge tokens a triple representable by at most two intervals of tokens contains a consecutive pair. Different triangles cannot reuse a pair, giving at most $m-1$. This rules out even thinning before that particular realization. [Tardos’s two-line theorem](https://doi.org/10.1007/BF01294464) requires separated intervals and cannot be imported for an arbitrary token order.

Searches on 2026-12-24 used “Tuza path powers”, “Tuza powers of paths”, “Tuza power of a path”, “Tuza proper interval triangles”, “Tuza unit interval graphs”, “Tuza co-chain graphs”, “Tuza geometric graphs”, “Tardos transversals homogeneous intervals”, “Aharoni Berger subtrees”, and “Skolem hooked sequences”. GitHub CLI issue and repository searches for “Tuza” with “path powers”, “unit interval” and “triangle”, or “powers of paths” returned no matches. Indexed GitHub, X, arXiv and Hexagon searches combining Tuza, interval graphs, powers, packing and covering yielded no exact prior robust theorem. X coverage was limited to public web indexing. These searches do not establish priority. The target and review criteria remain those of #343.
