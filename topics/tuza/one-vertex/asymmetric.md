# Only one of the two remaining links needs to become bipartite

[Independently reviewed](asymmetric-review.md) strengthening of [the link-switching theorem](activation.md) on 26 December 2026. The matching, packing and cover notation refers to [the marking argument](marking.md). The target remains [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343). No formal verification or priority claim.

## 1. Hypotheses and the two difficulties

**Theorem 1.** Suppose $G$ has a vertex $z$ with the following properties in $H=G-z$. Call a vertex initially active if its link in $H$ is bipartite. Call an edge bad if neither endpoint is initially active.

* Each bad edge $uv$ has at most two common neighbors in $H$.
* For each common neighbor $x$ of a bad edge $uv$, at least one of the links at $u,v$ in $H-x$ is bipartite. The endpoint may depend on $x$.

Then $\tau(G)\le2\nu(G)$.

The first hypothesis follows from the second if each bad edge has a fixed endpoint that works for all its common neighbors, by [Lemma A](activation.md). The order of the graph, the number of triangles on other edges and the degrees of all vertices are unrestricted.

There are two new difficulties when only one link becomes bipartite. First, we might have a fixed target without a spoke and need a bipartite link at that same target. Second, in the comparison of two links, the second one may be bipartite only before the missing edge is restored. We treat the first case directly using the common-neighbor bound. For the second we use a forced matching edge in one case and vary a matching while keeping a specified vertex unmatched in the other.

## 2. The first failure and its spokes

Both hypotheses pass to subgraphs retaining $z$, since nonbipartiteness in the smaller graph implies nonbipartiteness in the larger one. Take a first failure inside $G$, so all its proper subgraphs satisfy Tuza. Every edge has at least two triangles. If the first failure misses $z$, every vertex in it has a nonbipartite link by the ordinary matching reduction. Thus every edge has at most two common neighbors in this first failure. Each link consists of cycles, giving the matching reduction again. In a cycle match alternate edges, leaving disjoint edges in the even case and a consecutive pair plus otherwise disjoint edges in the odd case. The remaining edges admit a vertex cover of size at most the matching size. Henceforth write $G,H$ for the first failure retaining $z$ and its deletion.

For base vertices surviving on a set $S$, call a remaining vertex available when its link in the induced graph $H[S]$ is bipartite. This depends only on $S$. Thus deleting additional edges and then restoring some of them keeps all needed bipartitions. In any base triangle $xuv$ at least one of $u,v$ is available after deleting $x$.

Every initially active vertex sees $z$ by Lemma 2 of the marking argument. Suppose an initially inactive $t$ misses $z$ and is incident with a bad edge $tu$. Its link in $G$ is its link in $H$. The vertex $u$ has degree at most two in this link. Therefore deleting a common neighbor $x$ of $t,u$ cannot make the link at $t$ bipartite. Indeed the [local matching observation in Section 2](activation.md) at $t$ with exception $x$ would require $u$ to have degree at least two even after deleting $x$. Consequently $u$ becomes available upon deletion of **every** such $x$, and the same argument at $u$ proves that $u$ sees $z$.

In particular every base neighbor $u$ of any $t$ missing $z$ sees $z$ and becomes available after deleting a common neighbor of $u,t$. There is an initially active vertex adjacent to $t$. Otherwise every neighbor has degree two in the full link at $t$ and the cycle reduction applies. Take such a neighbor $x$ and use Lemma 2 of the marking argument with a maximum matching at $x$ covering $t$. Its partner $u$ sees $z$ and is available after deleting $x$. The packing switch of Lemma 2 uses just this spoke. Apply the fixed-target descent of Lemma 3 there. Each subsequent partner is a base neighbor of $t$ and is available after deleting the current center, since that center is a common neighbor. Thus the descent runs to a contradiction. This proves that $z$ is universal.

There is at least one initially active vertex. Otherwise all links in $H$ have maximum degree two. Choose a vertex $x$ and an odd cycle component of its base link. Match $z$ to one cycle vertex $y$ and take a perfect matching on the remaining path of $2q$ vertices. The two vertices $y,z$ together with one endpoint of each of the $q-1$ remaining path edges cover the remaining edges there. On every other path or cycle component match alternate edges and cover the remaining ones within the matching size. The full link thus has a matching whose removal leaves a vertex cover of at most its size. This is a reduction.

## 3. A fixed target with its spoke missing

The three equalities are

$$
\tau(R)=2\nu(R),\qquad \tau(R+yt)=2\nu(R)+1,\qquad
\nu(R+yt-yz)=\nu(R). \tag{1}
$$

As before $R+yt$ is a proper subgraph of $G$ retaining $z$ and $yt$ is a base edge. In this section $t$ is initially inactive and $zt$ is the only missing spoke. We first give a stopping rule that does not require $y$ to be available.

**Lemma A.** Suppose $yt$ is bad, one of its common neighbors in $H$ has already been deleted, and $t$ is available. Then (1) is impossible.

**Proof.** Put $k=\nu(R)$. Restoring $yt$ must create a triangle, and $zt$ is absent. There is just one such triangle $ytv$ since $yt$ is bad and a common neighbor was deleted. Let $T,T^+$ be the base links at $t$ before and after restoration, with matching numbers $r,r^+$. If $r^+=r$, pack a maximum matching of $T$ at $t$ in $R$ and pay the matching and the edges from $t$ to a minimum vertex cover of $T^+$. This covers even $R+yt$ at cost $2r$ beyond a cover of the remainder, impossible by (1).

Hence $r^+=r+1$ and some maximum matching $M$ of $T$ exposes $v$. Put $D=R-t-M$. The matching reduction in $R$ is exact since $zt$ is missing, so $D$ is tight with $\nu(D)=k-r$. In $R+yt-yz$, append $M$ at $t$ and $ytv$. It follows that

$$
\nu(D-yz-yv)\le k-r-1.
$$

Deleting these two edges from the tight graph $D$ must reduce its cover number by two. Thus $D$ has a minimum cover containing $yv$. Extend that cover back to $R$ at cost $2r$ and it already covers the only added triangle $ytv$, contradicting (1). $\square$

**Lemma B.** If $y$ is available then (1) is impossible.

**Proof.** Follow the descent of Lemma 3 in the marking argument. Use an edge $ut$ of a maximum matching in the augmented base link at $y$ covering $t$, and transfer (1) to $ut$ after deleting $y$ and the matching. The switch uses $uz$ and needs no link at $u$ yet. If $u$ is available after deleting $y$, continue. Otherwise $u$ is initially inactive. Thus $ut$ is bad, one common neighbor $y$ has been deleted, and $t$ is now available. Lemma A stops the descent in this case. Every other step decreases the number of vertices. $\square$

## 4. The minimal comparison

Return to (1) with all surviving spokes present, $y$ available, and at least one base triangle at $y$ after restoration. Such an instance exists by the first paragraph of [Section 4 of the link-switching proof](activation.md). The argument needs only an initially active vertex $x$ with perfect matching in its base link and an edge $yt$ of the matching with $y$ available after deleting $x$. Perfectness follows by appending a triangle through $z$ on any unmatched neighbor. If $y$ is initially active then $yt$ has a second common neighbor in $H$ by the local matching observation at $y$ with exception $z$. If $y$ is initially inactive its nonbipartite link still has an edge after removing $x$, since it had an odd cycle. In both cases we get a base triangle through $y$ avoided by all matching edges except possibly $yt$ because the link of $x$ contains no triangle.

Minimize the vertex count and put $k=\nu(R)$. Apply the endpoint argument of Section 3 of the marking proof with availability evaluated on the smaller vertex set. In particular, in a smaller instance at $u,v$ with $u$ available and all spokes present, $u$ has no surviving base neighbor in the smaller graph before restoration and no minimum cover contains $vz$.

Use Lemmas 5 and 6 of the marking argument with availability of matched endpoints and of $w\in W_y$ tested **after deleting** $y$. Every edge in $T_y$ has an endpoint available then, and every switch uses an existing spoke. Thus $r=\mu(T_y)$ increases by one upon restoration of $yt$, where $\mu$ denotes matching number and $T_y$ is the base link at $y$ in $R$. Moreover every $w\in W_y$ available after deleting $y$ has only $y,t$ as base neighbors in $R$, and at least one $w\in W_y$ is unavailable after deleting $y$. Recall that $W_y$ consists of the common base neighbors that can be left unmatched by a maximum matching in $T_y$.

The last conclusion makes $t$ available after deleting $y$. Therefore the actual base link $T_t$ in $R$ is bipartite, since $t$ is not adjacent to $y$ in $R$. Its augmented link might not be. Put $s=\mu(T_t)$ and define $W_t$ analogously using $T_t$. The two links $T_y,T_t$ have disjoint edges as before since a common edge would give a four-clique through $y$ in the current induced base graph.

## 5. When the exposed sets are disjoint

Suppose $W_y\cap W_t=\varnothing$. Choose $w\in W_y$ unavailable after deleting $y$. Every maximum matching of $T_t$ covers $w$, say by $uw$. Use $M$ of size $r$ at $y$ missing $w$, and $N$ of size $s-1$ at $t$ obtained by dropping $uw$. As in Lemma 7 of the marking proof put

$$
D=R-\lbrace y,t\rbrace-M-N,\qquad p=r+s+1.
$$

The packings by $M,N,ywz,twu$ in $R$ and by $M,N,ytw,tuz$ in $R+yt-yz$ give

$$
\nu(D-zw-uw)\le k-p,\qquad \nu(D-zu)\le k-p.
$$

We claim $\tau(D-zw)\ge 2(k-p)+1$.

If $t$ was initially active, the cover proof in Lemma 7 applies unchanged since its augmented link is bipartite. If $W_y=\lbrace w\rbrace$, use the same cover, with an arbitrary minimum vertex cover of $T_t-w$. The minimum vertex cover on the $y$ side chosen as in Lemma 6 meets all other restored triangles $ytv$.

In the remaining case $t$ was initially inactive and there is another $w'\in W_y$. Such a $w'$ cannot be available after deleting $y$, since then its only base neighbors in $R$ would be $y,t$ and it would be isolated in $T_t$, contrary to disjointness. Thus $tw'$ is bad. It has at most two common neighbors in $H$, including $y$. The degree of $w'$ in $T_t$ is at most one, and it is matched in every maximum matching by disjointness. Also $w'\ne u$ since otherwise $ww'$ belongs to both links. Its unique incident edge therefore belongs to $N$ and is forced in every maximum matching of $T_t$. Consequently $T_t-N$ has a vertex cover of size at most $s-1$. To extend a cover from $D-zw$ to $R+yt$, pay $M,N$, the edges to minimum vertex covers of $T_y,T_t-N$ respectively, and $yz,zt,yt,zw$. This covers all lost triangles and costs at most

$$
r+(s-1)+r+(s-1)+4=2p.
$$

This proves the claim in all cases.

Hence $D-zw-uw$ is tight and satisfies (1) at $uw$, as in Lemma 7 of the marking proof. The target $w$ is initially inactive and its spoke is the only missing one. If $u$ is available after deleting both centers, Lemma B is a contradiction. Otherwise $uw$ is bad and $w$ has become available after deletion of the common neighbor $t$. Lemma A is a contradiction.

## 6. When a common exposed vertex exists

Suppose $w\in W_y\cap W_t$. Choose maximum matchings $M,N$ at $y,t$ respectively, both exposing $w$. Use $D,p$ as in Section 5 but now $|N|=s$. The comparison in Lemma 8 of the marking proof uses only the two actual bipartite links. The packing by $M,N,ytw$ in $R+yt-yz$ and the cover extension by $M,N$, both vertex covers and $yz,zt,yt$ show that $D$ is tight with $\nu(D)=k-p$. For any $av\in N$ and endpoint $a$ available after deletion of both centers, the switch from $tav$ to $taz$ gives a smaller instance of (1). Thus $a$ has no base neighbor in $D$ and no minimum cover of $D$ contains $vz$.

Every edge of $T_t$ has an endpoint available after deleting both centers. We claim that every edge outside $N$ touches $w$. Otherwise let $bv$ be such an edge missing $w$, with $b$ available after the deletions. It remains in $D$, so neither endpoint can be matched and available. In particular $b$ is unmatched. Thus $v$ is matched to some $a$, and $v$ is unavailable. Replace $av$ by $bv$ in $N$. This is another maximum matching missing $w$. The argument just given shows that $b$ has no base neighbor in the corresponding $D'$. Its only base neighbor in $D$ is therefore $v$. Packing $bvz$ in $D$, paying $bz,vz$ and deleting $b$ and $vz$ forces a minimum cover of $D$ containing $vz$, a contradiction since $a$ is available.

Thus one edge $tw$ suffices to cover the triangles at $t$ left by $N$ in the base graph of $R$. This saves against the original cover extension if $s\ge2$. The same saving holds if $s=1$ and there are no edges outside $N$. Both would contradict (1).

Suppose $s=1$ and $N=\lbrace av\rbrace$, with $a$ available after deletion of both centers. The only possible further edge in $T_t$ is $wv$. Indeed it must touch $w$ by the claim and meet $av$ by the matching number. The edge $wa$ would leave $a$ with a base neighbor in $D$. No minimum cover of $D$ can contain $wv$, since then no vertex cover payment at $t$ would be needed in the original extension. Therefore a maximum packing of $D$ can avoid $wv,wz$ simultaneously. A loss of one triangle would force both edges into a minimum cover by tightness. The spoke $az$ is automatically unused, since $a$ has no base neighbor in $D$. Append $M$ at $y$ and the three triangles

$$
ywz,\qquad tvw,\qquad taz
$$

in $R$. Their only edges in $D$ are $wz,wv,az$. This gives $k+1$ triangles, impossible.

Finally $s=0$ gives the last contradiction of Lemma 8. A second base neighbor $u\ne w$ of $t$ would permit appending $M,ytw,tuz$ in $R+yt-yz$ to a maximum packing of $D$ avoiding $zu$. If there is no such neighbor, pay only $M$, the vertex cover payments at $y$, and $yz,wt$ to extend from $D$ to $R+yt$ at cost $2p$. Both cases contradict (1). This proves the theorem.

## 7. Why the asymmetric hypothesis changes the test

Take two copies of the example of [Section 5 of the link-switching proof](activation.md) with $m=4$. Identify their exceptional vertices $z$ and the two vertices of $U$, and also identify one corresponding vertex from each of $V',L_V,R_V$. Keep all other vertices separate and use exactly the union of the edges. Thus the two copies share $z$, the pair in $U$ and one triangle disjoint from that pair.

The link at each member of $U$ in the base graph now contains two disjoint nonbipartite links from the previous example. The bad edges go between $U$ and one of the two copies of $V$. For each, deleting either common neighbor makes the link at its $V$ endpoint bipartite but leaves a nonbipartite link at its $U$ endpoint. The next check verifies the exact hypotheses and distinguishes this example from the earlier tests. It does not claim that no other method could prove the graph inequality here.

For a check against [two-deletion marking](after-center.md), try every exceptional vertex. After its deletion the marking process marks every remaining vertex. Moreover, for each choice of a second vertex with bipartite link in the first deletion, even the marking process **after both deletions** marks every remaining vertex.

For a check against the matching endpoint test of [Lluís Eriksson, Definition 2.3, p. 4](https://airr.science/papers/ARR-2026-0A6X7NTV5C944BBB/versions/v1/ARR-2026-0A6X7NTV5C944BBB-v1.pdf#page=4) and [Ruilin Shi, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269), the links at private vertices are unchanged from the previous example. Each shared center has a link obtained by taking the union of its two old links. Fix a proposed cover $C$ in that link. Call a remaining vertex eligible if it is isolated or belongs to an isolated edge after removing $C$. As in the previous example at least $|C|$ eligible vertices are needed for the reduction. A globally eligible vertex must be eligible in each copy containing it. Give weight one to a shared vertex and two to a private vertex in each old link. The computation verifies that the total eligible weight in either old link is strictly less than the cover weight if the local cover is nonempty. If it is empty there are no eligible vertices, by minimum degree two in the old link. Summing proves the required strict inequality for every nonempty global choice. An empty cover does not suffice either.

The scripts require standard Python 3 with assertions enabled and run from this directory. The second script reads the graph definition from the first. First reproduce the link tests on a single copy. Then check the glued example.

~~~sh
python3 -B activation-test.py
python3 -B asymmetric-test.py
~~~

The second script checks the bipartite links and marking process directly on vertices. Its last count enumerates the nonempty cover profiles for shared centers by counts within each class of interchangeable vertices of one old link, splitting off every identified vertex class. Expected output for that script is

~~~text
vertices 52 bad edges 8 two-deletion tests 45
shared center classes 5 nonempty weighted cover profiles 1384659
~~~

The [first script](activation-test.py) and [second script](asymmetric-test.py) check only the example. Theorem 1 is independent of those calculations. Cases with bad edges in three or more base triangles, or with neither link available after deletion, remain outside the test.
