# Opposite requests in an eleven-owner graph

This example supplements the [common-terminal theorem](joint.md#setting-and-tests). It was added after the independent agent-assisted review. See [the exact checks](comparison.py) and [their output](comparison.txt). Every lowercase letter except $x$ denotes a head. Uppercase letters denote exterior vertices. Start with the edges of these eleven packed triangles.

$$
abR,\ ahS,\ cdR,\ ckS,\ acT,\ apW,\ aqV,\ cmL,\ cnP,\ awZ,\ phY .
$$

Add the ordinary labels $RS,WV,LP,WZ$, the single matching edge $WE$ and the legs $bT,dT,aE$. Use rows $a,c$ and make both $aT,cT$ live.

## The cut and cover

* The only triangle on heads is $aph$, with the retained column edge $ph$.
* The alternates $acR,acS$ use packed legs on both sides. No tip is exposed, since the only contact on $WE$ is $aWE$.
* No contact uses a leg of $acT$, and neither leg is dormant. The intersection test has an empty list.

The mixed bases $ab,cd$ have alternates $abT,cdT$. The two paths $ab\to aT\to t_{ac}$ and $cd\to cT\to t_{ac}$ end at the same terminal. The remaining paths are direct arcs from labels to rows. The unique minimum cut consists of the two rows and $t_{ac}$. Indeed, the arcs from $WV,WZ$ to $a$ and from $RS,LP$ to $c$ require at least two vertices, with equality only for the two rows. The two longer paths need one more vertex and share only their terminal. After deleting the three cut vertices, $aT,cT$ are both reachable. The cover buys the two spokes, the nine mixed row legs, both legs of $acT$ and $ph$, for fourteen edges.

## Four packing numbers

Both [implementations](README.md#reproduction) check that the three required packing numbers are eleven. Here is a direct count. The displayed owners give the lower bound. For the upper bound, consider an arbitrary packing in $F$ or in $(F-M)+xU$. We will assign different head edges to its triangles.

Every triangle with two heads uses its own base, including a triangle through $x$. Assign the triangle $aph$ to $ph$. The exterior edges form a forest. Thus the only triangles left are the contacts $aRS,cRS,cLP,aWV,aWZ$ and, in $F$ only, $aWE$. Each will receive a head edge still unassigned.

* In $F$, the contact $aWE$ can use $ap$, since it blocks the only two-head triangle $apW$ on that edge. It precludes both other contacts using $aW$.
* For $aWV$ use one of $ap,aq$. For $aWZ$ use one of $ap,aw$. These contacts cannot both occur. Each blocks the unique two-head triangle with an exterior tip on each of its two candidate bases, and at most one of those bases can have a triangle through $x$, as both would use $xa$. Similarly $cLP$ can use one of $cm,cn$.
* If $aRS$ occurs, it blocks $ahS$ and $abR$. Use $ah$ unless $xah$ occurs. In that case $xab$ and $xac$ cannot occur. Use $ab$ unless $abT$ occurs too. In this last case use $ac$, since $aRS$ and $abT$ block all three choices $acR,acS,acT$. For $cRS$ the same argument uses $ck,cd,ac$ in turn, with $c$ in place of $a$. The two contacts cannot compete for $ac$ because they share $RS$.

Thus at most eleven triangles fit in either graph, and $F-M$ is a subgraph of both. In $F+xU$, replacing $apW$ by $xap,aWE$ gives twelve edge-disjoint triangles. Removing $WE$ loses at most one triangle, so the augmented rank is exactly twelve.

## Comparison with earlier tests

This input misses three earlier sets of hypotheses. The heads $a,c$ occur in ordinary contacts and are adjacent, violating [independence](https://github.com/ProgramComputer/open-math-research/blob/e32324954f4ad8a4d155adacbd01f5a76eaf7108/topics/tuza/one-vertex/transfer/cut/global-cut.md#statement). The triangle $aph$ violates the [triangle-free head hypothesis](https://github.com/ProgramComputer/open-math-research/blob/e32324954f4ad8a4d155adacbd01f5a76eaf7108/topics/tuza/one-vertex/transfer/switches/adjacent/dense.md). Every packing consisting of two-head triangles and using all head edges must use $apW$, the only such triangle on $ap$. Its leg $aW$ sees three labels $WV,WZ,WE$, exceeding the [two-label condition](https://github.com/ProgramComputer/open-math-research/blob/e32324954f4ad8a4d155adacbd01f5a76eaf7108/topics/tuza/one-vertex/transfer/forest.md#the-bound). This compares the stated sufficient conditions only. In fact, buying all bases and all labels also fits the budget on this graph.
