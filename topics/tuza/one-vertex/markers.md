# A triangle required edge by edge after a link reduction

Structural reduction on [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. This investigates the obstruction by near-tight pairs from [Ruilin Shi's further questions](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2742-L2750) in a different, locally produced remainder. It does not answer that question in full. No priority or formal verification claim.

## 1. The necessary triangle

The aim is to expose a rigid part of a putative first failure. A matching in the link removes several triangles at a time. Retaining just one matching edge creates a triangle with three different one-edge deletions, each of which would have to be near equality. We will exploit all three, since many examples can satisfy a single numerical equality.

Use the notation $\tau,\nu$ and the first failure $G$ of the joint assertion as in [the joint marking proof](joint-local.md). In particular, by [Shi's Lemma 2.1](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L170-L212), two adjacent edges of a four-clique cannot both have triangle multiplicity two. We also use his [clique exposure observation](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2500-L2517). In a five-clique too, edges not in any outside triangle form a matching.

Suppose $x,z$ are adjacent and the link $T$ at $x$ in $G-z$ is bipartite. Choose any maximum matching $M$ in $T$ containing a pair $\alpha\beta$ whose two ends both see $z$. This last condition is an additional hypothesis. For example it holds for every matched pair when $z$ sees the rest of the neighborhood of $x$. Put

$$
S=\alpha\beta z,\quad F=G-x-(M\setminus\lbrace \alpha\beta\rbrace),\quad
h=\nu(G)-|M|,\quad D=F-E(S).
$$

Call the vertices of $S$ terminals and its edges bases. A page at a base is a triangle using that base and a vertex outside $S$. The outside vertex is its tip. The two edges through the tip are its marks. All pages at a given base form a book. All pages and marks below are in $F$.

**Proposition 1.** At least two bases have pages. The following equations hold.

$$
\tau(F)=2h,\qquad \nu(F)=h+1,\qquad
\tau(F-e)=2h-1,\qquad \nu(F-e)=h
\quad(e\in E(S)).
$$

In particular every maximum packing of $F$ uses all three bases. For each $e$, all remaining bases with pages belong to the unique unclassified triangle component of $F-e$.

**Proof.** At least two bases belong to triangles outside the four-clique on $x,\alpha,\beta,z$. Each such triangle survives in $F$, since the matching edges removed miss the vertices of $S$.

For any $e$, any packing of $F-e$ extends by the $|M|-1$ matching triangles at $x$ away from $\alpha\beta$ and by the triangle on $x$ and $e$. Thus $\nu(F-e)\le h$. A cover of $F$ extends by the $|M|-1$ removed matching edges, $xz$, and the edges of $x$ to a minimum vertex cover of $T$. By König's theorem this costs $2|M|$, so $\tau(F)\ge2h$.

No clique component of $F-e$ contains a remaining base $ij$. Indeed in such a clique $K$ of order four or five choose $p\notin\lbrace i,j\rbrace$ not adjacent to $x$ in $G$. The clique cannot contain the remaining vertex $k$ of $S$ since one base is absent. If both other vertices of a four-subset containing $ij$ were neighbors of $x$, three of its vertices outside $z$ would give a triangle in $T$. Hence such $p$ exists.

Neither $ip$ nor $jp$ can gain an outside triangle in $G$ by restoring $x$ or the deleted matching edges, since $p$ misses $x$ and none of $i,j,p$ is touched by those matching edges. Restoring $e$ cannot help either. It would require $p$ adjacent to $k$, which already sees one of $i,j$ in $F-e$. The triangle on that endpoint, $p,k$ would put $k$ in $K$. Hence $K$ has adjacent unexposed edges in $G$, impossible by the clique observation.

So $F-e$ is unclassified for each $e$, because at least one remaining base has a page. The joint assertion in the proper subgraph $F-e$ gives

$$
2h-1\le\tau(F)-1\le\tau(F-e)\le2\nu(F-e)-1\le2h-1.
$$

The deficits $2\nu-\tau$ of its triangle components add to one, proving the component statement. A clique component in $F$ containing $S$ is also impossible. One vertex $p$ of the clique outside $S$ cannot see $x$, since $\alpha,\beta,p$ form a triangle. Again both $p\alpha,p\beta$ have no outside triangle in $G$. Thus $F$ is unclassified too. Its packing number must be at least $h+1$, with equality by deleting one base. $\square$

The component conclusion is essential. For example start with a triangle $S$ and attach two new vertices to each edge, joining them to each other and both endpoints of that edge. This gives three edge-disjoint four-cliques and the central triangle. The only triangles are those in the three cliques and $S$. Thus $\nu=4$ by packing $S$ and a triangle avoiding its base in each clique, and $\tau=6$ by using two opposite edges including the base in each clique. Deleting any base leaves two four-cliques and two triangles meeting at one edge, giving $\nu=3,\ \tau=5$. All numerical conditions hold, but the surviving bases lie in classified components.

## 2. What the pages must block

A graph is near-tight if its cover number is one less than twice its packing number. Write $d=2h-\tau(D)$. Restoring any base can increase the cover number by at most one, so $1\le d\le3$. If $\nu(D)<h$ then $\nu(D)=h-1$. In that case $D$ is classified when $d=2$ and near-tight when $d=3$. A classified $D$ would allow any two pages in different books with distinct tips to be appended to a maximum packing of $D$. Indeed every clique component meets at most one vertex of $S$ and can avoid two incident edges. This would exceed $h$ after restoring only those two bases. But in this case a packing of $F$ of size $h+1$ must use the three bases on three separate pages. It cannot use $S$ since $\nu(D)=h-1$. Thus the classified case is impossible.

Henceforth assume $\nu(D)=h$. Every page has a pair of marks meeting all maximum packings in $D$. For every two pages on distinct bases with distinct tips the four marks together must cost at least two triangles of the packing. Otherwise append the pages in $F$ with the third base still absent, contradicting Proposition 1. These conditions hold regardless of the other vertices.

An edge is unavoidable if every maximum packing uses it. A page is **assigned** to a triangle component $C$ of $D$ if the marks in $C$ meet every maximum packing there. Each page can be assigned somewhere by combining packings. No classified component qualifies, since one clique meets at most one terminal and can avoid the incident marks. If a page has only one mark in $C$ and is assigned there, this mark is unavoidable in $C$.

**Lemma 2.** Let $C$ be a near-tight triangle component of $D$. Fix a set $B$ of one or two bases and any pages on these bases assigned to $C$. Either a minimum cover of $C$ meets all these pages or one of the following holds.

1. The component $C$ is a four-clique or five-clique minus a base $e\in B$.
2. There are two bases in $B$, with common endpoint $t$. The component $C$ is a single triangle $tab$ where $a,b$ are outside $S$. One assigned page uses $ta$ and has its second mark outside $C$. Another assigned page on the other base uses $tb$ and has its second mark outside $C$.

**Proof.** First suppose every assigned page has both marks in $C$. Add to $C$ only the bases with assigned pages under consideration, obtaining $C'$. Any packing in $C'$ extends by maximum packings in the other components to a packing in $F$ missing at least one base. Thus $\nu(C')=\nu(C)$. If $\tau(C')=\tau(C)$, a minimum cover must use only edges in $C$, as all those payments are already needed in $C$. Otherwise $\tau(C')=2\nu(C)$ and $C'$ is classified. All the added edges are on triangles sharing edges with $C$, hence belong to the same clique. This clique cannot contain two different bases since the third is absent. Thus there is one added edge and we are in case 1.

Now some assigned page has only one mark in $C$, say $g=ta$ where $t$ is a terminal and $a$ is outside $S$. Then $g$ is unavoidable. By [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414), $C-g$ is classified with packing number one less, and some triangle $tab$ of $C$ has both $tb,ab$ on no triangle in $C-g$. The vertex $b$ too lies outside $S$ since $t$ is a terminal.

Every assigned page must meet $tab$. Otherwise append $tab$ to a maximum packing of $C-g$ avoiding both marks of that page in $C$. This is possible by choosing independently in each clique, as each sees at most one terminal. The resulting packing contradicts assignment. Thus every assigned page uses $ta$ or $tb$. If they all use $ta$, a minimum cover of $C-g$ together with $ta$ suffices.

Suppose one uses $tb$ and thus has its other mark $ub$ for a terminal $u\ne t$. Then $tab$ is the only triangle on $ta$ in $C$. Indeed if $taq$ were another, the edges $tq,aq$ could be avoided by a maximum packing of $C-g$ also avoiding $ub$ if present. No clique there can contain $ub$ together with $tq$ or $aq$ since neither $tb$ nor $ab$ lies on any triangle there. Appending $taq$ would give a maximum packing of $C$ missing the marks of the page through $tb$. Thus $tab$ is the only triangle on $ta$, and since $tb,ab$ were free in $C-g$, the whole component $C$ is this triangle. The pages through $ta,tb$ cannot have the same base $tu$, since then $uab$ would be another triangle on $ab$. This gives case 2. $\square$

**Theorem 3.** Suppose $\nu(D)=h$. If every unclassified triangle component of $D$ is near-tight, there is exactly one such component.

**Proof.** The number of these components equals $d$. We have $1\le d\le3$. Assign each page to one component as above. In case 1 of Lemma 2, the component admits assignments only from the one indicated book, and every such page has both marks there. Indeed the only terminals in the component are the endpoints of its missing edge. Every individual edge at such a terminal can be avoided by a maximum packing. In a four-clique minus an edge take the triangle through the other terminal. In a five-clique minus an edge choose two distinct edges of the triangle on the three nonterminals, and append one terminal to each to make two edge-disjoint triangles. For the prescribed terminal use the edge avoiding the other endpoint of the edge to be avoided.

If $d=3$, each single book requires case 1 somewhere. Otherwise minimum covers of all components could absorb that book by Lemma 2, giving $\tau(F-e)\le\tau(D)+1=2h-2$ by paying the other surviving base in $F-e$. This contradicts Proposition 1. Thus the three components are all of case 1, one for each book.

More generally, if every unclassified component is of case 1, all pages are internal to components of that form and use only their respective missing bases. At least two books have pages by Proposition 1. With three components when $d=3$ we already proved the missing bases distinct. With two components when $d=2$ they must also be distinct to supply the two books. Hence each book with pages has a single supplying component. Restoring the two bases but leaving the third absent gives a clique component at each restored base, contrary to Proposition 1.

Suppose $d=2$. For each pair of bases there must be a component obstructing simultaneous absorption of the pair by a minimum cover. Otherwise we would cover the corresponding $F-e$ at cost $\tau(D)=2h-2$. If neither component is of case 1, both can obstruct only via case 2, and each can do that for only one pair of bases, namely the pair at its single terminal. This cannot obstruct all three pairs.

It remains that one component is a clique minus a base $uv$ and the other is of case 2, necessarily at the third terminal $t$ in order to obstruct the pair $tu,tv$. Thus this component is a triangle $tab$ supplying marks $ta,tb$ of pages with other marks $ua,vb$, respectively. The four marks cannot cost two packed triangles in $D$. Indeed in the first component $ua,vb$ cannot both occur, since then $a,b$ would both belong to that clique minus $uv$, forcing the edge $ab$ to be in two components. A single mark there can be avoided as above. Every classified component can avoid its marks too. Hence only $tab$ is lost. Appending both pages gives a packing of size $h+1$ in $F-uv$, impossible. $\square$

Thus if $\nu(D)=h$ then either $D$ has a single unclassified triangle component, or it has two with deficits one and two. The latter configuration, and the case $\nu(D)=h-1$ of Section 2, require additional arguments. This remains only a structural reduction for one kind of distinguished triangle.
