# Examples for the ordered switches

These examples accompany [the release lemma and cover theorem](layers.md). They separate the number of requests in the lemma from the factor-two question.

## 1. Why two routes do not always release three requested edges

Use three owners $p b_i a_i$ on separate pairs $b_i,a_i$. Take $p b_i$ as base and the triangles on tips $x,y$ as its routes. Use $b_i x,b_i y$ as anchors and $px,py$ as targets. All letters and indexed vertices are distinct. Use only the stated edges.

All triangles have the form $p b_i t$ with $t$ equal to $a_i,x$ or $y$. Thus the indicated packing is maximum. To free all three $p a_i$, every triangle has to use $px$ or $py$, leaving room for just two. All proper subsets of these three requests can be met by taking distinct tips from $x,y$ on the affected bases.

This example proves that the arbitrary-request version of Lemma 1 cannot use just two routes for three requests. Its three requested edges are not a triangle. Buying the three bases still covers everything.

## 2. Unbounded depth, reuse and number of pageless owners

Take width $w\ge4$ and depth $d\ge1$. Use two centers $u,v$. For each center $c$ separately, use $w$ owners per level $i=0,\ldots,d$. At level $i$ the owners are

$$
c b_{i,j} a_{i,j},\qquad 1\le j\le w
$$

with bases $c b_{i,j}$. The indexed vertices for the two centers are distinct. Each base at level zero has as its routes the three triangles on fresh tips $x_1,x_2,x_3$ common to that center only. Each base at level $i>0$ uses all the $a_{i-1,j}$ as route tips. The anchor of a route joins its tip to the base vertex other than $c$. Only the targets at level zero are unused. Every other target is a leg at the preceding level.

Finally pack $uvz$ at a fresh vertex $z$, with base $uv$. Use the level $d$ apices at both centers as route tips. A tip from center $u$ has target to $u$ and anchor to $v$, and the roles reverse for the other center. Take the union of all indicated triangles.

The off-center graph is bipartite between the $b$ vertices and the $a,x$ vertices, with $z$ isolated. At one center, apart from triangles using the other center, the last added neighbors from the opposite side have no further neighbors in that center's neighborhood. Consequently the only triangles using just one center are its owners and listed routes. The triangles using both centers are exactly the last owner and its routes. Thus the bases cover the graph, proving that the packing is maximum. There is no four-clique, since the common neighbors of $u,v$ are independent and a four-clique with just one center would require an off-center triangle.

The packing has $2w(d+1)+1$ owners. Just the $2w$ at level zero have pages. No common vertex occurs in every owner. The graph of triangles joined by shared edges is connected because each route shares a base with its owner, all level-zero owners at a center link through common targets, and every other owner has routes targeting earlier legs, including the final links between centers.

At level zero the $w$ owners at one center cannot all take routes, since only three targets exist there. Yet freeing $uz$ by the stipulated moves works. It activates the final owner, then an owner at each of the $d+1$ levels in decreasing order. This gives unbounded depth for a single request, even when the other owners have many routes.

## 3. A surviving pair of marked positions

Pack

$$
abc,\quad aij,\quad bik,\quad jtp,\quad kup,\quad atm,\quad buo.
$$

The list for Lemma 1 contains $abc$ only, with base $ac$ and routes on $x,y,z$. Add the edges of those routes and complete the six four-cliques

$$
aijt,\quad biku,\quad jtpq,\quad kupq,\quad atmn,\quad buol.
$$

Beyond the faces of the six cliques the only triangles are the first owner, its three routes and $abi$. They occur as stated by inspecting neighbor sets or by the direct enumeration below.

A packing takes at most one triangle on $ac$ and at most one from each of the six cliques. To exceed seven it must also take $abi$. It then has to use $jt$ within $aijt$ and $ku$ within $biku$, since it cannot reuse $ai,bi$. The faces of the units $jtpq,kupq$ avoiding those respective edges must both use $pq$. They cannot occur together. Thus the displayed packing is maximum.

The last four cliques are units. The first two supply the type 3 owners $aij,bik$ with tips $t,u$. Their marked positions include $ai,bi$, opposite $jt,ku$ respectively. They have two marks each because $at,bu$ are also packed. In Theorem 3 we therefore have $s=h=1$, with the sole listed leg $ab$ counted via $abi$. This illustrates why the theorem keeps a term for interactions with the core.

## 4. Reproduction

Use Python 3.10 or later with assertions enabled, the standard library, and a shell with diff. From this directory run

~~~sh
python3 -B examples.py | diff -u examples.log -
~~~

Expect no differences. The [script](examples.py) searches packings by including or excluding each available triangle in the first and third examples. It checks all eight subsets of the three designated spokes in the first one. In the second family it checks the full triangle lists for three parameters and simulates the last-leg release at each. At width four and depth one it also tries each of the 187,565 sets of at most three nonbase edges. A zero in the tests column of the [log](examples.log) means that this optional exhaustive step was skipped. These checks use no proof assistant.
