# A fifth color for an independent triangle transversal

26 December 2026 UTC. Reviewed partial result on [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). [Independent agent-assisted review](review.md) passed. No formal verification or priority claim.

## 1. Statement and strategy

**Theorem 6.** Let $G$ be a finite simple graph with an independent set $S$ meeting every triangle. Suppose that each vertex outside $S$ has at most five neighbors in $S$. Then $\tau(G)\le2\nu(G)$.

We use the notation and Lemmas 3 and 4 of [Simultaneous recoloring and the conflict graph, §§1–6](fans.md). Theorem 6 removes the four-vertex path condition of Theorem 2 there. Vamshi Jandhyala's [Theorem 1.1](https://hexagonmath.org/pdf/2612.03499v1#page=2) covers lists of size at most four and also some larger lists. We return to his mixed hypothesis in §6. Our argument allows payment for missing spokes, so it leaves open the separate question of gain on [p. 16](https://hexagonmath.org/pdf/2612.03499v1#page=16).

The difficulty is that two adjacent degree-two vertices in $D$ can both have degree two in the conflict graph $B$. Our cover permits us to make one of them eligible to pay a missing spoke. We exploit the freedom to make this choice differently in two estimates. We first strengthen the independent-set estimates by using the triangle-free property. Then a simultaneous recoloring limits the conflicts that are most expensive in the second estimate. The remaining choices can be coordinated on paths and cycles.

## 2. Two independent-set estimates

In the notation of [§6 of the preceding note](fans.md#6-choosing-which-centers-pay-a-missing-spoke), let $C$ consist of the vertices with $d_x=b_x=2$ outside the small stars. Let $Q_0$ consist of the vertices of $D$ of degree at least two outside $P_0\cup C$. Take a maximum independent set $P_1$ in $D[C]$, of size $k$. Put $m=p+r$, the number of edges of $D$ with both ends in $C\cup Q_0$. The numbers $s,k,l_0,c,\beta,m$ are independent of the particular maximum set chosen, as every vertex in $C$ has $d_x=b_x=2$. We use two possibly different maximum sets $P_1^{(1)},P_1^{(2)}$ in the two estimates. Subscripts 1 and 2 indicate the corresponding choices of $Q,e,Z$ and other quantities that can vary.

By Lemma 4 it suffices in **either** estimate to find an independent set in $B$ on $(P\cup L)\setminus Z$ of size at least

$$
s+k+l_0/2+e-m. \tag{1}
$$

The independence number of a triangle-free graph of maximum degree at most three is at least five fourteenths of its order, by Staton's theorem. See [Heckman and Thomas, *A new proof of the independence ratio of triangle-free cubic graphs*, p. 1](https://thomas.math.gatech.edu/PAP/514.pdf#page=1) and [the published article](https://doi.org/10.1016/S0012-365X(00)00242-9). This applies to every induced subgraph of $B$.

For the first estimate, count all eligible vertices. Summing the $D$-degrees of the nonlight vertices gives $|L|=l_0+2s+2k+c-2m$. Also $|Z_1|\le\beta-2e_1$. Our independent set has size at least $5(3s+3k+l_0+c-2m-\beta+2e_1)/14$. It reaches (1) if

$$
l_0\le(s+k)/2+5(c-\beta)/2+2m-2e_1. \tag{2}
$$

For the second estimate let $a_2=|L_0\cap Z_2|$ and let $b_2$ count the vertices in $Z_2$ on the $s$ small stars with centers in $P_0$. Take every remaining vertex of $L_0$ and an independent set on these remaining small-star vertices. Lemma 3 ensures their union is independent. We get size at least $l_0-a_2+5(3s-b_2)/14$. It reaches (1) if

$$
l_0\ge -s/7+2k+2a_2+5b_2/7+2e_2-2m. \tag{3}
$$

Since $b_2\le3s$, we have $5b_2/7\le b_2/2+9s/14$. Thus (2) and (3) cover all $l_0$ if the two choices satisfy

$$
2e_1+2e_2+2a_2+b_2/2
\le -3k/2+5(c-\beta)/2+4m. \tag{4}
$$

## 3. The two internal vertices of a four-vertex path

Call $x,y$ a **pair** if they are the internal vertices of a component $wxyz$ of $D$ that is a four-vertex path, and $x,y\in C$. There are $q$ pairs. In each of them a maximum independent set of $D[C]$ uses just one vertex. Fix the same maximum choices in the two estimates on all other components of $D[C]$. Let $Q_\ast$ be the fixed part of $Q$ outside the pairs, and let $\beta_\ast=\sum_{x\in Q_\ast}b_x$.

**Lemma 7.** The right side of (4) is at least $2\beta_\ast+5q/2$.

**Proof.** Each pair contributes one to $k$, two to both $c$ and $\beta$, and one to $m$, giving $5/2$. For the other components subtract $2\beta_\ast$ from the right side. Each vertex of $Q_0$ contributes $(5d_x-9b_x)/2\ge0$, since $b_x\le1$ there. Indeed $d_x\ge3$ forces this, and degree two with two conflicts would put the vertex in $C$ or at a small-star center with a single missing color. Edges of $D$ internal to $Q_0$ also give a nonnegative contribution.

As $d_x=2$ on $C$, the graph $D[C]$ consists of paths, isolated vertices and cycles. For a remaining component on $j$ vertices with independence number $t$, the $j-t$ vertices in $Q_\ast$ each contribute $-4$ after subtraction, and the $t$ others contribute $-3/2$ each. A cycle contributes $4j$ from its edges, leaving a positive total. A path, including a single vertex, contributes $4(j-1+u)$ from its edges and its $u$ edges to $Q_0$. The total is $5t/2-4+4u$. This is nonnegative unless $t=1$ and $u=0$. Then $j=1$ would give a small star, and $j=2$ would give a pair already counted. This proves the bound.

For a member $x$ of a pair let $a_x$ denote the number of its neighbors in $B$ belonging to $L_0$. A contact with $L_0$ means such a conflict edge.

**Lemma 8.** For each pair $x,y$ we have $a_x+a_y\le2$.

**Proof.** At $x$, the two colors of $A_x$ are exactly $j(wx)$ and $j(xy)$, since $d_x=b_x=2$. The analogous statement holds at $y$. At an endpoint of an isolated edge the only reachable used color is the color assigned to that edge by Lemma 3's proof. Thus each contact is through the color of either the middle edge $xy$ or one of the two outer edges $wx,yz$.

Recolor both outer edges to common missing colors at their respective ends. Simultaneously recolor all isolated edges involved in outer-color contacts, once each, in the same way. These edges are disjoint. Every recolored edge stays in $D$ and every outer-color contact enters $D$. Only $xy$ can be lost from $D$, so there is at most one outer-color contact.

Next, starting afresh, recolor the middle edge and all isolated edges involved in middle-color contacts. Only $wx,yz$ can be lost, so at most two contacts enter. If two enter, both outer edges must disappear. The sum of the degrees of $x,y$ remains four, and their sum of squares cannot decrease. The two outer vertices $w,z$ lose a total of two in the square sum. Each new contact increases the degree at an endpoint of an isolated edge, for a total increase of at least six there. This violates the second tie-break. Hence there is at most one middle-color contact, proving the lemma.

## 4. Paying for the conflict edges

**Lemma 9.** There are two choices of the maximum independent set in $D[C]$ such that the left side of (4) is at most $2\beta_\ast+5q/2$.

**Proof.** We describe a random joint choice for the two estimates. An upper bound on its expected cost gives the required deterministic choices. In each pair we specify the member in $Q$. The other member belongs to $P_1$.

Charge each edge of $B$ as follows.

* Charge two in each estimate for which both ends are in $Q$.
* In the second estimate only, charge two for an edge from $Q$ to $L_0$ and one half for an edge from $Q$ to one of the $3s$ vertices counted before the deletion in (3).
* All other edges cost zero.

These charges dominate the left side of (4). A vertex counted in $a_2$ or $b_2$ can be paid for more than once this way.

Allocate two per incidence of a vertex of $Q_\ast$ with an edge of $B$. Allocate $5/2$ per pair. Every pair has four incidences, two at each vertex. Its two members cannot be adjacent in $B$ since they are adjacent in $D$. By Lemma 8 only the following cases occur, up to order.

* For $(a_x,a_y)=(0,0)$ or $(1,0)$, choose a member of $Q$ uniformly from the pair for each estimate. Call this an ordinary pair. Pay one in expectation for each contact with $L_0$ and allocate one half per remaining incidence. The total is at most $5/2$.
* For $(a_x,a_y)=(2,0)$, choose uniformly for the first estimate and put $y$ in $Q$ in the second. Call this a forced pair. The contacts with $L_0$ cost zero. Allocate $5/4$ per remaining incidence, both at $y$.
* For $(a_x,a_y)=(1,1)$, call the pair balanced. Whatever the two choices, the two contacts with $L_0$ together cost two. Reserve one half per **pair** for the next step.

Make all the uniform choices independently. First consider the edges not involving balanced pairs. The incidences at $Q_\ast$ cover any contacts from $Q_\ast$ to $L_0$. Contacts with the $3s$ small-star vertices cost at most one half and can be paid at their other end. It remains to pay for edges whose ends can both lie in $Q$. Outside balanced pairs the probabilities of membership in $Q$ in the two estimates are $(1,1)$ at a fixed vertex of $Q_\ast$, $(1/2,1/2)$ at an ordinary member, and $(1/2,1)$ at the only possible endpoint of a forced pair. The other forced member has only contacts with $L_0$.

The following table gives the expected cost of such an edge and the allocations at its ends. Each expectation is twice the sum of the two products of membership probabilities, by independence between different pairs.

| Ends | Expected cost | Combined allocation |
| --- | ---: | ---: |
| Fixed, fixed | $4$ | $4$ |
| Fixed, ordinary | $2$ | $5/2$ |
| Fixed, forced | $3$ | $13/4$ |
| Ordinary, ordinary | $1$ | $1$ |
| Ordinary, forced | $3/2$ | $7/4$ |
| Forced, forced | $5/2$ | $5/2$ |

## 5. Coordinating the balanced pairs

Each member of a balanced pair has exactly one conflict edge outside its contact with $L_0$. Make an auxiliary graph on the balanced members. Include the $D$-edge within each pair and every $B$-edge between balanced members. Its components are alternating paths and even cycles. On a cycle put alternate vertices in $Q$ in each estimate. No internal conflict edge costs anything.

A path of $t$ pairs has $2t$ vertices, so alternating membership in $Q$ along it selects precisely one endpoint. Each endpoint has one conflict edge to the exterior, excluding the already counted contacts with $L_0$. Thus the path can expose either one of two exterior vertices to a possible charge while avoiding all internal charges. These two exterior vertices may coincide. Choose the direction separately for each estimate after seeing the choices of the ordinary and forced pairs.

If one exterior vertex can never be in $Q$ in either estimate, expose this vertex in both. The only possible cost is one half in the second estimate if it belongs to the $3s$ small-star vertices. The reserved $t/2$ covers this.

Otherwise expose a vertex outside $Q$ whenever possible. The path now costs two in an estimate precisely when both exterior vertices belong to $Q$. If the exterior vertices belong to different pairs or at least one is fixed, the preceding table applies to their two exterior incidences, including two incidences at the same fixed vertex. If the vertices are distinct members of the same pair the charge is zero.

There are two final cases. When the exterior vertices coincide at an ordinary member, the expected cost is two and their two incidences have total allocation one. When they coincide at a forced member, the expected cost is three and their allocation is $5/2$. Either coincidence requires $t\ge2$. For $t=1$ the two ends of the path are adjacent in $D$, and a common exterior neighbor in $B$ would form a triangle in $H$. Hence the reserve $t/2$ covers the deficit in either case.

Decisions on different paths do not affect each other. No allocation is used twice, since a path uses the exterior incidences only of its own two exterior edges. Summing these bounds on expectations proves Lemma 9.

**Conclusion of Theorem 6.** Lemmas 7 and 9 give (4), so at least one of (2) and (3) holds. Its independent set satisfies (1). Lemma 4 now gives a triangle edge cover of size at most $2\nu$.

## 6. Allowing some larger lists

Let $H_2$ consist of the edges $xy$ in $H$ with $|L_x\cap L_y|\ge2$.

**Corollary 10.** The conclusion of Theorem 6 holds if every vertex $x$ of $H$ satisfies at least one of $|L_x|\le5$ and $\deg_{H_2}(x)\le3$.

**Proof.** Every edge used to insert a color into $A_x$ has two common colors, namely its assigned color and the color missing at its other end that permitted the insertion. Every $B$-edge also has two common colors, its assigned color and one in the intersection of the reachable sets. These two sets of incident edges at $x$ are disjoint by definition of $B$. Thus $|A_x|+b_x\le\deg_{H_2}(x)$.

For larger lists under the stated condition the sum is at most three. In particular the conflict graph remains subcubic, no such vertex has $d_x=b_x=2$, and a small-star center of this kind outside $P_0$ has $b_x\le1$. These are all the required uses of the list-size bound in Lemmas 3–4 and 7–9. The proof therefore applies unchanged.
