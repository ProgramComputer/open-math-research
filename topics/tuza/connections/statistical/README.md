# Two partition functions for Tuza’s conjecture

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Proposed argument.** Independent review is pending. Lean and Rocq coverage is ⬜ None. No priority claim. The general inequality remains open.

## Exact comparison

For a finite simple graph with $m$ edges, put $A(x)=\sum_I x^{|I|}$ over triangle-free edge sets, and $M(x)=\sum_P x^{|P|}$ over packings of edge-disjoint triangles. These are the independent-set and matching partition functions of the 3-uniform hypergraph on graph edges whose triples are the triangles. Thus $\deg A=m-\tau$ and $\deg M=\nu$. Write $\succeq$ for coefficientwise domination. For each individual graph,

$$
\tau\le 2\nu
\quad\Longleftrightarrow\quad
A M^2\succeq (1+x)^m
\quad\Longleftrightarrow\quad
A(x) M(x)^2\ge (1+x)^m\text{ for every }x\ge0.
$$

Indeed all subsets of a fixed optimum contribute, so $A\succeq(1+x)^{m-\tau}$ and $M\succeq(1+x)^\nu$. The reverse follows by degrees as $x$ tends to infinity. This compares both integer objectives without a relaxation.

**Uniform interval.** The numerical inequality holds for $0\le x\le2$ even for arbitrary 3-uniform hypergraphs. Take any subset of the ground set, choose a canonical maximal matching inside it and remove the matched vertices. The remainder is independent. The matching and remainder reconstruct the subset. Therefore

$$
(1+x)^m\preceq A(x)M(x^3).
$$

Ordered pairs of matchings whose union is a matching contribute exactly $M(2x+x^2)$ to $M(x)^2$. Each member of the union occurs on the left, right or both. Now $x^3\le2x+x^2$ on the indicated interval. The substitution fails above 2. Extending to unbounded activities must use extra structure. The Fano plane has seven points, pairwise intersecting lines and transversal number three, so degree already rules out the unrestricted hypergraph version. Two points together meet only five lines, and any one line is a transversal.

## A stronger differential question

Is the following polynomial coefficientwise nonnegative?

$$
D=(1+x)(A'M+2AM')-mAM.
$$

Even numerical nonnegativity on an unbounded sequence of positive activities tending to infinity suffices by the leading term. Nonnegativity everywhere would make $A M^2/(1+x)^m$ nondecreasing, since its derivative is $MD/(1+x)^{m+1}$.

Call an edge blocked by $I$ if its addition completes a triangle. Put $B=\sum_I b(I)x^{|I|}$ with $b(I)$ the number of blocked edges. Counting unblocked absent edges by insertion gives $A'$, and occupied edges give $xA'$. Hence

$$
B=mA-(1+x)A',\qquad D=2(1+x)AM'-BM.
$$

Under the two separate probability laws proportional to the monomials at $x\gt 0$, numerical nonnegativity means $p\thinspace \mathbb E[b(I)]\le2\mathbb E[|P|]$, where $p=x/(1+x)$. The natural comparison for each edge individually, $p\Pr(e\text{ blocked})\le (2/3)\Pr(e\text{ packed})$, fails on the spine of a book with two pages. At $x=10$ the sides are $142000/209561$ and $40/63$. This rules out distributing every packing charge equally across its three edges.

At joint size $k$, a direct switching proof would need to charge all triples $(I,P,e)$ with $|I|+|P|=k$ and $e$ blocked to two copies of the pairs $(I,P)$ at that same size marked either at a packed triangle or at a triangle disjoint from the packing. This follows by expanding $xM'$ and $M'$. No such general charging rule has been established.

## Coefficient proof for books

For a book of $d\ge1$ triangles with one common edge and distinct other vertices, write $Q=(1+x)^{2d}$ and $R=(1+2x)^d$. Separating the spine states gives

$$
A=Q+xR,\qquad M=1+dx,\qquad
B=Q-R+2dx^2(1+2x)^{d-1}.
$$

We show $2A\succeq B$, which suffices since $D=(2A-B)M+2(d-1)A$. In $2A-B$ expand $Q=((1+2x)+x^2)^d$ and retain the first three terms, dropping the third when $d=1$. It suffices to show

$$
2R+2xR+\binom d2 x^4(1+2x)^{d-2}
\succeq dx^2(1+2x)^{d-1}.
$$

At each degree $2\le k\le d+1$, divide the three left coefficients by the right coefficient. The ratios are

$$
\frac{8(d-k+1)}{k(k-1)},\qquad
\frac4{k-1},\qquad
\frac{(k-2)(k-3)}{8(d-k+2)}.
$$

For $k\le5$ the middle ratio suffices. For $k=d+1\ge6$ the last suffices. Otherwise $6\le k\le d$, so the arithmetic-geometric mean inequality bounds the sum of the first and last from below by

$$
\sqrt{\frac{2(k-2)(k-3)}{k(k-1)}}\ge \frac{k-3}{k-1}.
$$

Squaring reduces the last inequality to $2(k-2)(k-1)\ge k(k-3)$. Adding the middle ratio finishes. For an edge partition with every triangle within one part, $A,M$ factor and $D=D_1A_2M_2+D_2A_1M_1$. Thus the differential comparison extends to arbitrary assemblies of books and other verified parts under this condition. This is a result on the strengthened comparison. Tuza’s inequality itself is immediate on books.

## Exact screen

Use Python 3.10 or later with the standard library. Run `python3 derivatives.py 7` for the full screen or omit the argument for order six. Every order through seven passed, including all 2,097,152 labeled graphs at order seven. The [checker](derivatives.py) prints the two polynomials in ascending order on complete graphs and the failed book comparison. It counts triangle-free subsets by inclusion-exclusion over omissions of edges of one triangle. It counts packings by separating avoidance of a fixed edge from each possible triangle covering it. Memoization uses the remaining graph edge mask. The direct coefficient loop checks $xD$, including its leading term. This experiment concerns the derivative question only.

## Provenance and limits

- [Zsolt Tuza, A conjecture on triangles of graphs, 1990](https://doi.org/10.1007/BF01787705), abstract, as screened in issue 343. The conjecture compares the minimum number of edges hitting all triangles with twice the maximum number of edge-disjoint triangles.
- [Davies, Jenssen, Perkins and Roberts, Independent sets, matchings, and occupancy fractions](https://doi.org/10.1112/jlms.12056) motivate the logarithmic derivative. Their regular graph extremal comparison does not compare these two hypergraph models.
- [Wan, Wang and Fan, Distribution of zeros of matching polynomials of hypergraphs](https://arxiv.org/abs/2206.09558) bound the largest modulus of roots of a signed matching polynomial. Its form here is $z^m M(-z^{-3})$. A bound on that modulus alone does not control the required comparison with $A$ at arbitrarily large positive activity. [Amini](https://arxiv.org/abs/1905.02264) uses a weaker hypergraph matching notion for stability.
- Web discovery queries on 24 December 2026 included `"Tuza" "partition function" packing triangles monomer dimer statistical mechanics`, `hard core hypergraph matchings Gibbs uniqueness zero free regular trees theorem`, `hypergraph independent sets triangle free graphs partition function lower bounds occupancy triangle free subgraphs`, `site:arxiv.org "matching polynomial" "hypergraphs" zeros hypergraph matchings correlation decay`, `site:github.com "Tuza" "two packings" cover contained supported` and `site:x.com "Tuza" "partition function" triangle packing`. This was a targeted title and abstract screen. Domain indexing is incomplete, especially on X. It did not establish novelty or audit the cited proofs. The elementary arguments above are self-contained.
