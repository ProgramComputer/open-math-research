# Local maxima of random projections for triangle packing

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Proposed argument.** Independent review is pending. Lean and Rocq coverage is ⬜ None. No priority claim.

## Statement

Delete edges outside all triangles. Let the remaining finite simple graph have $m\gt 0$ edges. A packing uses pairwise edge-disjoint triangles. A cover meets every triangle. Their maximum and minimum sizes are $\nu$ and $\tau$ respectively.

Choose any family $F$ of triangles and give each $T\in F$ a real unit vector $x_T\in\mathbb R^k$. Require $x_T\cdot x_U=0$ whenever distinct $T,U$ share an edge. Equivalently their Gram matrix is positive semidefinite with unit diagonal, zeros at the prescribed pairs and rank at most $k$. The rank condition matters.

* In dimension four, $\nu\ge p_4|F|$ where $p_4=1/2-(16/\pi)\arctan(1/17)\gt 0.20075$. Thus $\tau\le2\nu$ if $4p_4|F|\ge m$. This allows unbounded book number in the full graph. If every edge has four triangles and all triangles have such vectors, $\tau/\nu\le3/(8p_4)\lt 1.869$.
* In dimension five, $\nu\ge0.1479|F|$. In particular, suppose every edge belongs to exactly five triangles and all triangles admit the stated five-dimensional representation. Take $F$ to contain all triangles. Then $\tau\le2\nu$ whenever $D=\sum_v d_v^2/(2m)\le1700$, where $d_v$ denotes the graph degree. This second condition uses a vector bound on the cut as well.

Both packing inequalities hold for arbitrary nonnegative triangle weights if the left side is the maximum packing weight and $|F|$ is replaced by the sum of the weights in $F$. The cover conclusions are unweighted.

## Proof

The conflict graph on $F$ joins triangles sharing an edge. Its independent sets are packings. Each graph edge occurs in at most $k$ members of $F$ by orthogonality. Thus each triangle has at most $3(k-1)$ neighbors.

Take $z$ uniform on the unit sphere in $\mathbb R^k$ and retain the strict local maxima of $|z\cdot x_T|$. Adjacent triangles cannot both survive. Conditional on the score $r$ of $T$, the component of $z$ perpendicular to $x_T$ has length $\sqrt{1-r^2}$ and uniform direction. Each neighbor lies in that perpendicular space. Write $Q_j(s)$ for the probability that a uniform unit vector in $\mathbb R^j$ has absolute first coordinate at least $s$. The union bound gives survival probability at least

$$
\int_0^1 f_k(r)\max\left(0,1-3(k-1)Q_{k-1}\left(\frac{r}{\sqrt{1-r^2}}\right)\right)\thinspace dr,
$$

where $f_j$ is the density of the absolute coordinate. No independence of neighbors is used. Spherical latitude $r=\sin\theta$ has area proportional to $\cos^{j-2}\theta\thinspace d\theta$, so $f_j$ is proportional to $(1-r^2)^{(j-3)/2}$ on $[0,1]$. Taking the expectation of the sum of retained weights proves the packing bounds once the integrals are evaluated.

For $k=4$, $Q_3(s)=(1-s)_+$ and $f_4(r)=4\sqrt{1-r^2}/\pi$. The usual double cap $r\gt 1/\sqrt2$ contributes $1/2-1/\pi$, short of $3/16$ for four triangles per edge. The extra interval $8/\sqrt{145}\le r\le1/\sqrt2$ contributes

$$
\frac4\pi\int_{\arctan(8/9)}^{\pi/4} (9\sin\theta\cos\theta-8\cos^2\theta)\thinspace d\theta
=\frac{1-16\arctan(1/17)}{\pi}.
$$

A uniform random bipartition keeps half the edges in expectation and the crossing edges form a triangle-free graph. Hence $\tau\le m/2$. This proves the first cover conclusion.

For $k=5$, $f_5(r)=3(1-r^2)/2$. With $h=(1-s)_+$ for $s\ge0$,

$$
Q_4(s)=\frac4\pi\int_0^h \sqrt{2u}\sqrt{1-u/2}\thinspace du
\le\frac{8\sqrt2}{3\pi}h^{3/2}(1-3h/20),
$$

by $\sqrt{1-u/2}\le1-u/4$. The upper bound increases on $0\le h\le1$. [verify.py](verify.py) lower-bounds the survival integral on $[0.63,1]$ in intervals of length $10^{-4}$. It uses the left endpoint for the increasing conditional bound and integrates the density exactly with primitive $(3r-r^3)/2$. Integer square root encloses radicals. The alternating arctangent series and Machin's identity enclose $\pi$. The resulting rational sum exceeds $0.14794348$.

To bound the cut, use standard basis vectors $e_v$, put $a=1/50$ and take

$$
y_v=e_v-a\sum_{w\sim v}e_w.
$$

On an edge $uv$, $y_u\cdot y_v=-2a+5a^2$ because its endpoints have five common neighbors. Signs of projections along a uniform direction separate two vectors with probability their angle divided by $\pi$, by rotation in their plane. By $\arcsin x\ge x$ for $0\le x\le1$ and the arithmetic-geometric mean inequality, the gain over $1/2$ is at least

$$
\frac{2a-5a^2}{\pi\sqrt{(1+a^2d_u)(1+a^2d_v)}}
\ge\frac{2a-5a^2}{\pi(1+a^2(d_u+d_v)/2)}.
$$

Average over edges and use convexity of the reciprocal. The average of $(d_u+d_v)/2$ is $D$, so the gain exceeds $0.007$ for $D\le1700$. Thus $\tau\le0.493m=2(0.1479)(5m/3)\le2\nu$.

## Examples and obstruction

Use the nine bases of Cabello, Estebaranz and García-Alcaine, [equations (1)–(9)](https://arxiv.org/pdf/quant-ph/9706009v1#page=2). Each of the 18 rays occurs twice. Form a graph on the bases by joining each pair sharing a ray and labeling the edge with that ray. Inspection or the checker verifies simplicity and degree four.

For any odd $q\ge3$, replace vertex $i$ by $(i,s)$ for $s\in\mathbb Z/q\mathbb Z$. Replace $ij$ with $i\lt j$ by the edges $(i,s)(j,s+1)$ with the same label. This graph $H$ has odd order $N=9q$, degree four and no triangle. In a projected triangle, the two ascending steps from smallest to largest increase the second coordinate by two while the direct edge increases it by one.

Join $H$ to four independent vertices. Each triangle contains one of the four vertices and an edge $e$ of $H$. Represent that triangle by the unit ray label of $e$, left multiplied by $1,i,j,k$ in the quaternions according to the chosen vertex. Each multiplication is orthogonal, and the four images of any unit vector form an orthonormal basis. Consequently all triangles on any one edge have mutually orthogonal vectors. A proper four-coloring of the conflict graph would give a proper four-edge-coloring of $H$ in each layer. Each color would give a perfect matching, impossible for odd $N$. This distinguishes the vector hypothesis from proper four-coloring. Other methods may prove Tuza for these examples.

Identify one common spoke (an edge from one new vertex to a vertex of $H$) across $b$ otherwise disjoint copies. No new triangle straddles copies. Omit all triangles on this spoke from $F$. The remaining $b(8N-4)$ triangles retain the representation, since the only shared edge is unused. There are $b(6N-1)+1$ edges, so $4p_4|F|\gt m$ for $N\ge27$. The book number is $4b$ and an intact layer still rules out proper four-coloring.

Conversely $K_6$ has four triangles per edge but no dimension-four representation of all triangles. At one fixed vertex the triangles correspond to edges of $K_5$ and incident edges must be orthogonal. Use the four vectors at one vertex of this $K_5$ as coordinate axes. Label the other vertices $1,\ldots,4$. Edge $ij$ can only use coordinates outside $\lbrace i,j\rbrace$. Two incident such edges have at most one available coordinate in common, so orthogonality requires disjoint supports. At $i$ the three edges therefore each have singleton support. This gives a proper four-edge-coloring of $K_5$, impossible by parity. This obstruction concerns the representation alone.

## Checks and sources

With Python 3.9 or later run `python3 verify.py`. Expect lower bounds $0.200759052$, $0.147943481$ and $0.007199866$ displayed with downward truncation, all triangle frames verified for $q=3,5,7,9,11$, and rejection of all 729 support systems for $K_6$. These computations support the proof above.

The [issue screen](https://github.com/ProgramComputer/open-math-research/issues/343) gives [Tuza's original formulation](https://doi.org/10.1007/BF01787705). The [reported overlap-three theorem](https://github.com/pappa211/ai-math-experiments/tree/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-overlap-three) excludes rank three as a separate target. The proof above only uses elementary geometry, counting and the displayed finite bounds. Related searches on 24 December 2026 included the following.

* `Tuza packing triangles Lovasz theta semidefinite`, `triangle graph independent set edge clique covers`, `Witsenhausen double cap`. [Triangle graph background](https://andreamunaro.github.io/munaro-thesis.pdf#page=48) and [double-cap background](https://ems.press/content/serial-article-files/47484#page=52). Lovász theta upper-bounds the independence number, so its value alone cannot certify the required packing lower bound.
* `spectral perfect matchings linear 3 uniform hypergraphs`. [Local spectral criterion](https://arxiv.org/abs/2604.13726) requires large spectral radius in every link. In the triangle hypergraph each link is a matching, of radius at most one. This prevents that transfer.
* `Cabello 18 vectors 9 bases`, `site:github.com "Tuza" orthogonal representation triangle overlap four rank packing`, `site:x.com "Tuza" "triangle" conjecture overlap four orthogonality triangle packings`. Indexed results included [other partial approaches](https://gist.github.com/Magicalliuning/3a38273c2bfae8c5ea9998a1a2f754f4). No matching proof or X post surfaced in those bounded searches. Indexing is incomplete.

The remaining question is whether one can replace orthogonality with bounded total correlation and retain a large enough packing when full orthogonality fails. A universal dimension-four representation is already ruled out by the example above.
