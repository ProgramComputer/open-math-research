# A local matching lower bound without a triangle-free hypothesis

Proposed partial result, 26 December 2026. Let $W$ be a smallest exceptional graph as in [the triangle deficit theorem](triangle-deficit.md). Use $h=\nu(W)$.

**Theorem 1.** Let $L$ be the full link at any vertex $v$ in $W$. For every matching $M$ in $L$, the vertex cover number of the graph of edges in $L-M$ touching $V(M)$ is at least $|M|$.

The bound is strict in [the triangle-free component case](residual-endpoint.md) for nonempty matchings in such a component. Here equality is left open. We adapt [Shi's endpoint proof, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L388). Its exact cover extension applies when the link payment saves one. The argument for clique components below uses the small link restriction in place of Shi's lemma on separating a clique. We also handle the triangle-free remainder separately for the present deficit.

## 1. The matching test

Suppose the claimed lower bound fails. Choose a violating matching of largest size $m$, put $X=V(M)$ and take a minimum cover $C$ of the indicated graph. Remove the edges $M$ and all $vx$ with $x\in X$, obtaining $B$. Packing the triangles through $v$ on $M$ and paying $M$ and the spokes to $C$ gives

$$
2h-1\le \tau(B)+m+|C|\le 2(h-m)+2m-1.
$$

Thus $|C|=m-1$, $\nu(B)=h-m$ and $B$ is classified.

As in Shi's proof, call an edge of $B$ free when it lies on no triangle there. For $i=xa\in M$ call $xaw$ with $w\ne v$ an option, free if $xw,aw$ are free. Every $i$ has an option by the multiplicity conclusion of [the triangle deficit theorem](triangle-deficit.md). Each unit in $B$ sees at most one edge over all options for fixed $i$, since two neighbors of the missing endpoint in that unit would bring it into the unit by a triangle. Thus if an endpoint of $i$ belongs to $C$, then $i$ has a free option. Otherwise absorb all options in minimum unit covers and omit $i$, contradicting exactness.

Free options on different matching edges can share an edge only in the form $xab,yba$ for $xa,yb\in M$. In this event neither matching edge has any option outside these four vertices. Indeed an additional tip $p$ for $xa$ would allow the triangles $xap,yba,vxb$ in place of the two at $v$. The remaining units can avoid the marks $xp,ap$, and the other old edges used are free, giving $h+1$ triangles. The same argument applies to $yb$.

## 2. Excluding the units

There is no unit containing $v$. Otherwise its vertices off $v$ form a whole component of the link induced on vertices outside $X$. For a four-clique unit the opposite face would have no external triangles in $W$, since the three vertices are unmatched. This violates the multiplicity-two conclusion of the triangle deficit theorem. For a five-clique unit augment $M$ by a perfect matching of that component, a four-clique. Its other edges are covered by two more vertices and all contacts with $X$ were covered by $C$. This gives a larger violating matching.

For a unit $U$ missing $v$ write $A=V(U)\cap V(L)$. At most one vertex of $A$ is unmatched, since two would form a triangle through $v$ in $B$. Hence all but at most one lie in $C$.

Exposures not internal to $A$ can only arise via matching edges, and there is at most one such exposure per vertex of $A$. Thus $|A|\le2$ would give at most three exposures meeting at most four vertices. For a four-clique this violates the multiplicity-two conclusion. For a five-clique it leaves a vertex with a complete link component of order four, contrary to [the small component theorem](small-components.md).

Suppose $|A|\ge3$. If $z\in A$ were unmatched, take a matched $x\in A\cap C$. We could replace the triangle at $v$ on its matching edge by a free option and $vxz$. The option cannot use $xz$ since this edge is in $U$. The two old edges $xz,vz$ can be avoided simultaneously in optimum unit packings, an augmentation. So all of $A$ is matched.

For each vertex in $A\cap C$ fix a free option at its matching edge. For any two such vertices $x,y$ their free options must conflict. Otherwise we could replace both triangles through $v$ by the two options and $vxy$, avoiding $xy$ in the unit. A conflict requires each chosen tip to be on the other's matching edge, ruling out three such vertices. Therefore $|A|=3$ and $A\cap C=\lbrace x,y\rbrace$. By Section 1 neither matching edge at $x,y$ admits a tip outside the four endpoints. Thus neither $x$ nor $y$ can have an exposure to a vertex of $U$ off $A$. In a four-clique this would give two incident edges of multiplicity two. In a five-clique the third vertex of $A$ can expose at most one edge to the two outside vertices, again leaving a complete link component of order four.

## 3. A triangle-free remainder

We record the contradiction in the remaining case separately because here it does not require any assumption about the cover $C$.

**Lemma 2.** For any matching $M$ in a link at $v$, the remainder $B$ formed in Section 1 cannot be triangle-free with $\nu(W)=|M|$.

**Proof.** Every vertex in $W$ is adjacent to $v$ or is $v$ itself. Otherwise an edge incident with a nonneighbor would lie on at most one triangle, since a lost triangle could only use a matching edge at its other end. Thus $W$ is the cone over $L$. Every triangle in $L$ contains exactly one matching edge and all options are free.

When two options conflict as in Section 1, we must have $xy\in E(L)$. Otherwise $xa$ has just the two tips $v,b$, and $xb$ has just the two tips $v,a$, since a further triangle off $v$ would have to use $xa$ or $yb$. These are incident edges of multiplicity two in a four-clique, impossible.

So each conflicting pair lies in a five-clique on $v$ and the four matched endpoints. By Section 1 neither of the two matching edges has an option outside the four endpoints. Since every triangle off $v$ uses a matching edge, none of the six link edges there has an external triangle. The pairs of matching edges so grouped are disjoint, and the resulting five-cliques share only $v$.

For every matching edge outside these pairs, choose an option. All choices are edge-disjoint. No choice uses a link edge in one of the five-cliques, since the latter have no external triangles on their link edges. Optimize independently inside the five-cliques. This gives $m$ triangles. If any link edge outside the five-cliques were unused, we could adjoin its triangle at $v$. Indeed the chosen options use no spokes and we can choose the optimum in each five-clique to avoid any two prescribed spokes.

Thus every link edge outside the five-cliques is used for **every** choice. In particular every matching edge outside those pairs has a unique option. Changing a choice would leave its former nonmatching edges unused. The triangles off $v$ are therefore exactly the triangles in the grouped four-cliques of the link and the individual option triangles. In the latter case adjoining $v$ gives a four-clique with all exposures at $v$, which is impossible by the triangle deficit theorem. Hence $W$ is a union of edge-disjoint five-cliques, again impossible. $\square$

The absence of any unit in Section 2 would force the situation ruled out by Lemma 2, proving Theorem 1. $\square$
