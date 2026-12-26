# The clique rank after a blocking pair in Shi's question

Proposed continuation for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No formal verification claim.

## 1. Statement

Ruilin Shi asks [whether a pair can meet all maximum packings after deleting a triangle from a first failure](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2742-L2754). This note gives a restriction on the smaller graph if that happens. Unlike [the two-edge avoidance result](no-blocking-pair.md), it does not require the near-tight graph itself to be smallest.

Use [the notation of the near-tight reduction](bipartite-core.md), including clique rank $r$. A first failure $H$ is edge-minimal for failure of the joint assertion, with isolated vertices discarded. Write $k=\nu(H)$.

**Theorem 1.** Let $T$ be any triangle in $H$. Let $D$ be any two edges of $H-E(T)$ and put $F=H-E(T)-D$. If $\nu(F)<k-1$, then

$$
\nu(F)=k-2,\qquad \tau(F)=2k-5,\qquad r(F)\le k-4.
$$

The only unclassified triangle component of $F$ is not a five-wheel. Thus $F$ is exceptional and contains a smallest exceptional subgraph, to which the link, exposure and two-edge avoidance restrictions apply.

We use four results from Shi's pinned manuscript as hypotheses. The local proof below does not constitute an independent review of those results.

* [First failure and endpoint matching conditions](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L167-L271). We have $\tau(H)=2k$, every edge belongs to at least two triangles, and no component of a link can be a triangle. For the last point, matching one edge and paying the other vertex in the link violates the endpoint condition.
* [Degree and small vertex lemmas](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L505-L566). Each vertex has degree five with at least nine edges in its link, or degree at least seven. Vertices of degree five are independent.
* [Near-triangle theorem and proof](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2491-L2574). The packing number after deleting $E(T)$ is $k-1$. In every four- or five-clique of $H$ the edges on no outside triangle form a matching.
* [Seven-edge deletion theorem](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2674-L2741). A nonempty deletion of at most seven edges does not give a classified graph.

As in [Shi’s corollary for a blocking triple](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2734-L2739), these imply $\nu(F)=k-2$ and $\tau(F)=2k-5$. Indeed $2k-5\le\tau(F)\le2\nu(F)-1$ and $\nu(F)\le k-2$. Moreover $F$ has no unavoidable edge by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414) and no two-edge deletion from $F$ leaves a classified graph.

## 2. Counting the positions that can be affected

Suppose the conclusion fails. Write $P$ for the unclassified triangle component of $F$. By [Lemma 5 of the near-tight reduction and its shape list](bipartite-core.md), the possibilities are as follows.

1. A five-wheel.
2. A five-clique with one unit attached along an edge.
3. A four-clique with three units attached along three pairwise intersecting edges.

Indeed rank at least $k-3$ is rank exactly one short of $\nu(F)$. A five-clique missing an edge could be made classified by deleting two edges incident with a tip of the missing edge. With at most two attachments on a four-clique, delete a matching of two opposite central edges avoiding the attachment edges. This also leaves a classified graph.

Call the other triangle components of $F$ isolated units. Call a vertex of $P$ private if it belongs to only one of its displayed cliques. For a wheel count the five rim vertices as private. Write $p=|V(P)|$ and $b$ for the number of private vertices. The key constraint is that almost every private vertex needs to be an endpoint of the five deletions or to share its position with an isolated unit.

Set

$$
E=E(T)\cup D,\qquad S=V(T)\cup V(D),\qquad s=|S|\le7.
$$

A vertex $v$ outside $S$ has a link in $H$ obtained from its link in $F$ by adding at most the five edges in $E$. If $v$ lies outside the triangle support of $F$, this allows at most five link edges, impossible by the degree conditions and minimum link degree two. Thus every such vertex belongs to a component of $F$.

Let $q$ count the isolated units. For such a unit $U$, restoring $D$ adds at most three exposures. Each edge contributes at most one exposure from triangles using that deletion alone, by the outside-neighbor property of an isolated clique. At most one triangle can use both deletions. By the near-triangle proof, however, among the vertices of $U$ outside $T$ all but a matching of their edges must already be exposed in $H-E(T)$. Hence $U$ is a four-clique meeting $T$ in one vertex, and at least two edges on its remaining three vertices gain exposures from $D$.

**Lemma 2.** Let $v\notin S$. Suppose it is private in $P$ and is on no isolated unit, or belongs to just one isolated unit and is outside $P$. This is impossible except for at most two such vertices, each private in a five-clique. If there is any such exception, $s=5$. If there are two, $P$ consists of two five-cliques with one shared edge and $b=6$.

**Proof.** For a wheel rim the link begins with two edges. It would need all five additions, giving a seven-vertex link with all degrees two. The triangle formed by the three added edges of $T$ would then be a whole component, impossible.

For a vertex in just one clique its link begins with a complete graph $L$ on three or four vertices and isolated vertices. Let $j$ be the number of other vertices of the full link in $H$. At least $|L|-1$ distinct vertices of $L$ must touch added edges, by the matching condition for unexposed edges of the original clique. Each of the $j$ others needs at least two incidences among the five additions. Also $T$ meets $L$ in at most one vertex, since all edges inside $L$ are in $F$.

If $|L|=3$, the final link has at most eight edges, so the degree of $v$ is at least seven. Then $j\ge4$ and $2j+2\le10$, forcing equality, all five additions and degree two at every outside vertex. If $T$ misses $L$, the triangle is a whole link component. If it meets $L$, two incidences at its single vertex there cannot account for the required two distinct vertices of $L$.

If $|L|=4$ and the degree is at least seven, $j\ge3$ and $2j+3\le10$. Thus $j=3$ and all five edges are added. The triangle $T$ meets $L$, since otherwise the two edges of $D$ can touch at most two vertices of $L$. Both edges of $D$ must run from $L$ to outside vertices. The outside vertex not on $T$ requires both of them. Thus the other two outside vertices on $T$ have no further neighbors in the link. Match their joining edge and pay their common neighbor, violating the endpoint condition.

The remaining possibility is a degree-five vertex with $|L|=4$. Its one outside neighbor $z$ needs at least three neighbors in $L$, since the link has at least nine edges. At most one comes from $T$. Thus $z$ belongs to $T$ and both edges of $D$ run from $z$ to vertices of $L$ outside $T$. This implies $s=5$. By the isolated unit count above no isolated unit has order five. For every such vertex its five-clique must contain both endpoints of $D$ other than $z$. At most two listed five-cliques can share this edge, and two such degree-five vertices in the same clique would be adjacent. If two five-cliques share the edge, they give precisely the second listed shape, with six private vertices. $\square$

Let $\epsilon$ count the exceptions of Lemma 2. In particular $s+\epsilon\le7$.

## 3. Isolated units

By the same count before Lemma 2, **each edge of $D$ joins a vertex of $U$ outside $T$ to a vertex outside $U$**. Indeed with at most one such deleted adjacency only one of those three edges could be exposed, since every vertex outside $U$ has at most one old neighbor in $U$. Write $R_U=V(U)\cap S$ for the resulting projection.

Each isolated unit meets $P$ in at most one vertex. To see this, each listed $P$ has diameter two. A further edge between its vertices is impossible, since it would belong to a triangle on the support of $P$. Thus two shared vertices would give a shared edge. Different isolated units also meet in at most one vertex.

**Lemma 3.** If $q>0$, then

$$
\left|\bigcup_U R_U\right|\ge q+2,
$$

with strict inequality for $q>1$.

**Proof.** If $D$ is a matching then each projection consists of one vertex of $T$ and one endpoint from each of the two edges of $D$. There are at most four projections since no pair of endpoints may recur. Two projections already have union of size at least five. Three have size at least six by pairwise intersection at most one. Four projections require both choices at both edges and at least two vertices in $T$. If they used just two in $T$, all four endpoint pairs occur and each $T$ vertex is used with each choice on either edge. The two $T$ vertices lie in different units, but taking one of them with the two endpoints assigned to the other for one pair would give a triangle on edges of three distinct units. This is impossible in $F$. Thus the union has size at least seven in this case.

If the two deletions have a common endpoint, a projection either contains both leaves and a vertex in $T$, or contains the center and a vertex in $T$. There is at most one unit of the first kind. A unit of the second kind has two further vertices off $S$. Both must be shared by Lemma 2, and at most one can be shared with $P$. The other must therefore be shared with a unit of the first kind, as units of the second kind already meet at the center. There can be only one such unit of the second kind, since the unit of the first kind has only one position off $S$ and two of the second kind cannot also share that position. In the case of two units their projections are disjoint since they already share a vertex outside $S$. The stated bounds follow. $\square$

## 4. The final edge count

Every private vertex of $P$ is in $S$ or on an isolated unit, except possibly for the vertices of Lemma 2. Since each unit meets $P$ in at most one vertex,

$$
b\le s-\left|\bigcup_U R_U\right|+q+\epsilon.
$$

For the degree contradiction put $n=|V(H)|$ and $m=|E(H)|$. If $u$ vertices have degree five, the degree bounds and their independence give

$$
2m\ge7n-2u,\qquad m\ge5u,\qquad 12m\ge35n.
$$

If $q>0$, Lemma 3 gives $b\le s-2+\epsilon\le5$. Every listed $P$ has at least five private vertices. Two exceptions would give six, and one would give $s+\epsilon=6$. Thus equality forces $s=7$, $\epsilon=0$, $q=1$ and either a five-wheel or a five-clique with a four-clique attached. The isolated unit has a projection of size three and its remaining vertex outside $S$ must lie in $P$ by Lemma 2. All other vertices of $S$ lie in $P$ by equality. Thus $n=p+3$. Each of those three outside vertices sees at most two vertices of $P$ in $F$, since its neighbors there are independent and the independence number is two. Hence

$$
m\le |E(P)|+3+6+5.
$$

For the wheel this gives $m\le24$ on nine vertices. For the two cliques it gives $m\le29$ on ten vertices. Both violate $12m\ge35n$.

It remains to consider $q=0$. Every vertex outside $P$ lies in $S$. Let $f=n-p$ count them. Then $f\le s-b+\epsilon\le7-b$. Their old neighbors in $P$ are independent sets, so

$$
m\le |E(P)|+f\alpha(P)+\binom{f}{2}+5.
$$

For the three-attachment cases the private vertices include all those off the attachment edges in each attached unit. These contribute two per four-clique and three per five-clique. There is one more private vertex in the central clique if the three edges form a triangle. The independence number is at most four, by taking at most one vertex per clique.

Here are the bounds with $b\le7$. The triangle of three attachment edges is included only for completeness. Paying all three in their units already covers the central four-clique, so this case cannot be near-tight. In the last column the entries correspond in order to $f=0,1,\ldots,7-b$, using the displayed inequality.

| Shape | $p$ | $b$ | Upper bounds on $m$ |
|---|---:|---:|---|
| Five-wheel | 6 | 5 | 15, 17, 20 |
| Five-clique and four-clique | 7 | 5 | 20, 22, 25 |
| Two five-cliques | 8 | 6 | 24, 26 |
| Three four-cliques on a star | 10 | 6 | 26, 30 |
| Three four-cliques on a triangle | 10 | 7 | 26 |
| Two four-cliques and one five-clique on a star | 11 | 7 | 30 |

All entries contradict $12m\ge35n$ except possibly the two five-cliques for $f=0$. Here $n=8$ and $m\le24$. The degree sum requires at least four vertices of degree five. But an independent set of four in an eight-vertex graph has degree at most four at each of its vertices.

This proves Theorem 1. $\square$

The result keeps the clique rank defect and the exceptional component after one blocking pair. The remaining problem is to exclude a blocking pair for the larger graph itself, or show that iterating this operation retains sufficient structure.
