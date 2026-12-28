# Choosing additional switches by weights on bases

Proposed extension of the [terminal argument](terminal.md) for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 28 December 2026 UTC. [Independent mathematical review](potential-review.md). No formal verification. The graph, packing, matching, rank assumptions and independent set $A$ of active heads are as in that argument. A leg means any edge joining a head and an exterior vertex, whether packed or free. No acyclicity condition from that argument is assumed.

## 1. The flexible boundary

The first proof replaces a base by its active leg when a row is purchased. We may allow the same exchange on an inactive owner. This changes which alternates create additional obligations. The aim is to choose enough exchanges that the remaining conflicts between them have an order.

Consider only owners $abR$ with $a\in A$. Since $A$ is independent, $b\notin A$. A base $ab$ is **required** if its owner is active and **forbidden** if some alternate $abT$ has its leg $aT$ free. No base is both, by the one-step observation of the terminal argument. Choose a set $S$ of these bases containing all required bases and no forbidden bases. When the left vertex for $a$ is purchased, buy $aR$ instead of the base for every $ab\in S$.

At each exterior $T$ consider the retained owners $acT$ with $a\in A$ and $ac\notin S$. Draw a directed arc from $a$ to $d$ if $ab\in S$ and $dbT$ is another retained owner there. Thus $abT$ is an alternate on a base in $S$.

**Proposition 1.** If all these directed graphs are acyclic, then $\tau(F+xU)\le 2q$.

*Proof.* Call a leg $aT$ available if its owner $acT$ has $ac\in S$ and $a\in A$. Every active leg is available. For every alternate $abT$ on $ab\in S$ where $aT$ is unavailable, $aT$ must be packed because $ab$ is not forbidden. Its owner is retained. Call $aT$ a terminal. The other leg of this retained owner is its mate. Both legs of the retained owner are inactive.

Use the three incidence rules of the terminal argument, replacing “active leg” by “available leg” and the right vertices for active bases by the bases in $S$. More explicitly, a contact touching a terminal is assigned to one such terminal, a remaining contact with an available leg is assigned to its head, and any other contact to a fresh vertex. Each joins its assigned vertex to its exterior label. An alternate $abT$ on $ab\in S$ with unavailable $aT$ gives the incidence from its terminal $aT$ to $ab$.

To lift a matching, keep the contacts assigned to heads or fresh vertices. They are disjoint. Ordinary contacts join their own rows since both legs are active. Contacts assigned to heads have distinct heads and distinct exterior labels. The kept contacts assigned to fresh vertices have no active leg, so cannot meet any ordinary contact. Distinct selected labels belonging to $M$ have disjoint exterior endpoints. For every matched terminal use its retained owner as a provisional triangle, discarding the supplying contact if it was a contact. Conflicts are possible only where a kept contact on $M$ meets a mate. At most one such mate is blocked at each $T$. When one is blocked, every matched terminal at that $T$ is matched to a base in $S$, since the only matching label there is already used by the kept contact.

Replace the blocked retained owner by the alternate supplying its terminal incidence. This keeps its terminal and changes its other leg to one at a head outside $A$. If that leg is a mate of another matched terminal, continue at that terminal. Each continuation follows an arc, so the process stops without repetition. The modified triangles have pairwise distinct legs, since the new mates are the subsequent old mates followed by a previously unused leg. The initial blocked mate is avoided. Paths at different $T$ use disjoint legs. Even across paths the new bases are distinct by the matching, and they cannot be retained bases since they belong to $S$. This gives as many edge-disjoint triangles in $F$ as matching edges.

A minimum vertex cover of the incidence graph thus costs at most $q$ by König's theorem. Replace selected fresh vertices by their sole neighbors. Pay for selected exterior labels, selected bases in $S$, selected terminal legs and selected head spokes. In addition buy one edge per owner using the switch rule above. Every omitted base has its $x$-triangle covered and each of its old alternates met either on an available leg or by its incidence. Contacts are met by their incidences. No wholly exterior or wholly head triangle exists. This proves the bound. $\square$

## 2. Linear conditions

Changing a switch on a base affects alternate obligations at every exterior vertex at once. We can coordinate these changes by assigning one real weight $`w_{ab}`$ to each base with $a\in A$.

For each $T$ fix the matching $`N_T`$ of all bases $ac$ of owners $acT$ with $a\in A$. On its endpoints use all head edges joining its $A$-side to its other side. Ignore edges entirely outside $A$. Consider these linear conditions.

1. Required bases have weight at least $1$, and forbidden bases have weight at most $-1$.
2. For every $T$, the given matching $`N_T`$ has maximum total weight among perfect matchings on those same endpoints in this bipartite graph.

**Theorem 2.** Whenever these linear conditions have a solution, the transfer bound $\tau(F+xU)\le 2q$ holds.

*Proof.* Let $S$ consist of the positive bases. A directed cycle in Proposition 1 at $T$ would replace its retained matching edges, each of weight at most zero, by its distinct positive cross edges. This would preserve the endpoint sets and increase weight, contrary to condition 2. Apply the proposition. $\square$

The condition can also be specified with only one extra variable $`p_{T,a}`$ per $`ac\in N_T`$. For every $`ac,db\in N_T`$ with $ab$ present impose

$$
w_{ab}-w_{db}\le p_{T,a}-p_{T,d}.
$$

Summing along a cycle gives condition 2 because the difference of two perfect matchings splits into alternating cycles. Conversely, condition 2 says there is no cycle of positive total length in the directed graph on the $A$-endpoints with arc $a\to d$ of length $`w_{ab}-w_{db}`$. The largest length of a directed walk starting at $a$ is finite, since deleting any cycle cannot shorten a walk. Taking it as $`p_{T,a}`$ proves the displayed inequalities by prepending one arc. Empty walks are allowed.

A simpler sufficient condition uses an order of the active heads. Whenever $ab$ is required and $db$ forbidden, require $a$ earlier than $d$. If this order exists, give earlier heads larger values $`u_a`$ separated by at least two. Choose $`v_b`$ with $`u_a-v_b\ge1`$ for every required $ab$ and $`u_d-v_b\le-1`$ for every forbidden $db$, separately for each $b$. Taking $`w_{ab}=u_a-v_b`$ works because every perfect matching on a fixed pair of endpoint sets has the same weight.

## 3. What failure of the linear conditions means

For an alternating cycle at $T$ let $z$ be its incidence vector of cross edges minus the incidence vector of the removed native edges. Coordinates are indexed by bases with an endpoint in $A$. The set of vectors $z$ is finite. The weight conditions fail exactly when some nonnegative combination $v$ of these vectors has all the following properties.

* Its coordinates are zero off the required and forbidden bases.
* Its coordinates are nonnegative on the required bases and nonpositive on the forbidden ones.
* It is nonzero.

Indeed $z\cdot w\le0$ for all these vectors, whereas any such $v$ would satisfy $v\cdot w>0$. Conversely, apply Farkas' lemma to the inequalities $z\cdot w\le0$, $`-w_e\le-1`$ on required edges and $`w_e\le-1`$ on forbidden edges. A contradictory nonnegative combination gives the stated $v$, with a strictly positive multiplier on at least one sign condition. Required and forbidden edges are disjoint.

Every such $v$ has zero sum at each head. In particular a failure involves both required and forbidden bases, with a balanced circulation through the intervening alternates. This is only a certificate against the linear test. It does not disprove the transfer or rule out Proposition 1 with a different choice of $S$.

## 4. A family separating the criteria

Here the original terminal graphs have reachable cycles. The [ordered-head criterion](ordered.md) and the simpler order test of §2 both fail. The linear conditions hold, and the price of requiring every base in the cover can exceed $2q$ by arbitrarily much.

### Construction

Fix an integer $r\ge 1$. Use two groups indexed by $s=0,1$, with three rows $i=0,1,2$ in each group. Unless otherwise stated, letters with a suppressed group index refer to vertices in the current group and all specified new vertices are distinct. A prime denotes the other group. Only $h$ and the heads $`p_{i,j,k}`$ below have no group index.

For each group use heads $`a_i,d_i,e_i`$ on the left and $`b_i^0,b_i^1,c_i,f_i`$ on the right. Additional right heads are $h$ and $`p_{i,j,k}`$ for $2\le j\le r$ and $1\le k\le 5$. The following lists specify packed triangles. Include all their edges.

* At each of two exterior vertices $T^u$, $u\in\lbrace 0,1\rbrace$, include the three owners $`a_i b_i^u T^u`$.
* For each $i$ use distinct exterior vertices $`W_i,L_i,V_i`$. Include the five owners

$$
a_i c_i W_i,\qquad d_i b_i^0 W_i,\qquad
a_i f_i L_i,\qquad e_i c_i L_i,\qquad d_i f_i V_i.
$$

* In row $`a_i`$ form $r$ cycles of new exterior vertices. The first has length seven. Associate its seven vertices with the seven different right heads

$$
b_j^0,\ b_j^1,\ f'_j\quad (j\ne i),\qquad h.
$$

Here $j$ ranges over the two other row indices. For each remaining cycle $j$ use five new exterior vertices associated with $`p_{i,j,1},\ldots,p_{i,j,5}`$. Any cyclic order suffices within each cycle. For each such association of an exterior vertex $R$ with a head $b$ include the owner $`a_i bR`$.

Add the cycle edges themselves. For each $T^u$ introduce a new exterior vertex $Z^u$ and the legs $`b_i^u Z^u`$ for every $i$. Add the free legs $`a_i V_i`$ for all rows.

Finally add the following matching $M$ of exterior edges.

* Include every $T^u Z^u$.
* Pair the cycle vertices associated with each fixed right head. Each $`b_j^u`$ occurs twice among the cycle vertices of its group, each $`f_j`$ twice among those of the other group, and each $`p_{i,j,k}`$ once in each group. The six vertices associated with $h$ are paired between groups at equal row indices.

There are no other edges. The heads form $U$. Every base is used exactly once, and each packed leg is used exactly once. There are $42$ owners off the cycles and $6(5r+2)$ on them. Thus

$$
q=30r+54.
$$

### Triangles and ranks

Both induced graphs on the heads and on the exterior are triangle-free. The former is bipartite. The latter consists of isolated vertices, isolated edges, and cycles of lengths five or seven joined by matching edges between different cycles. No triangle can use two matching edges, and one would have to join vertices of the same cycle.

The ordinary contacts are precisely the cycle edges with their row head. Each contact on a matching edge between cycles uses the associated common right head. The other contacts are the three at each $T^u Z^u$. For triangles with two heads the complete list is read off independently at each exterior vertex.

* At $T^u$ all pairs $`a_i b_j^u`$ occur.
* At $`W_i,L_i,V_i`$ the only pairs besides the native bases are $`a_i b_i^0,a_i c_i,a_i f_i`$, respectively.
* At each cycle vertex only its owner's base occurs. No base occurs at $Z^u$.

To bound $\nu(F)$, replace any $`a_i f_i V_i`$ in a packing by $`d_i f_i V_i`$. The latter uses the same $`f_i V_i`$, and its other two edges occur in no other old triangle. After this change every triangle uses two packed legs except for a possible contact at each $T^u Z^u$, which uses one. Such a contact occupies one of the three right legs at $T^u$, leaving at least one left leg there unused, since all other triangles there pair a left leg with a right leg. The losses at different $T^u$ are distinct. Counting the $2q$ packed legs proves $\nu(F)\le q$. The owners give equality also in $F-M$.

For $K=(F-M)+xU$, separate the triangles by their unique left head. At an auxiliary left head $`d_i`$ or $`e_i`$, every triangle uses a base, giving an upper bound equal to its number of bases. At $`a_i`$ write $`m_i`$ for the number of bases. There are $`m_i`$ packed legs, the free leg $`a_i V_i`$ and the spoke $`xa_i`$. An ordinary contact uses two of these edges and a triangle on a base uses one. Exceeding $`m_i`$ requires at least one ordinary contact. The leg count then forces exactly one such contact, all $`m_i`$ bases and all $`m_i+2`$ legs or spokes, for an excess of one.

That excess requires $`a_i f_i V_i`$. To keep both bases at $`d_i`$ the packing would have to use $`xd_i f_i`$ and then $`d_i b_i^0 W_i`$. The leg $`a_i W_i`$ would now require $`a_i c_i W_i`$, leaving no way to use $`a_i L_i`$. Thus one base at $`d_i`$ must be lost. Distinct excesses charge different auxiliary heads, proving $\nu(K)\le q$. Again the owners give equality.

### Comparison and cost

The active heads are exactly the six $`a_i`$ across the two groups. They are independent. At each $T^u$ every active head of the group has an arc to both other active heads. All three mates there occur on the matching label $T^u Z^u$. Thus the acyclicity test fails. For each $i\ne j$ in the same group, the ordered-head set $`B(a_i,a_j)`$ contains both $`b_j^0`$ and $`b_j^1`$. At the earliest head of that group neither ordering alternative holds.

The only forbidden bases are $`a_i f_i`$, by the free alternates at $`V_i`$. The simpler order in §2 would require each $`a_i`$ to precede every $`a'_j`$ with $j\ne i$, since $`a_i f'_j`$ is required and $`a'_j f'_j`$ forbidden. The reverse comparisons are required too.

For the linear test give the diagonal bases $`a_i b_i^u`$ weight two, each required base weight one, each forbidden base weight minus one, and the remaining bases with a left head in $A$ weight zero. Only the $T^u$ support more than one native owner with a head in $A$. There the diagonal has maximum weight. Thus Theorem 2 applies.

In any cover retaining every base, the ordinary contacts of a row need exactly $4+3(r-1)=3r+1$ extra edges. Each purchase covers at most two consecutive contacts and a minimum vertex cover of each odd cycle realizes the lower bound using row legs. The $15r+6$ contacts on matching edges between cycles are pairwise edge-disjoint and share no edge with the ordinary contacts. The four other matching labels require one more purchase each, independent of these costs. Buying the labels attains that bound. The exact cost with all bases is therefore

$$
q+6(3r+1)+(15r+6)+4=2q+3r-38.
$$

It exceeds $2q$ for all $r\ge13$.
