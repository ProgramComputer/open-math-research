# Local optimality with every triangle individually extendable

**Companion result, 24 December 2026.** [Independent agent-assisted review](review/README.md) passed. No Lean or Rocq coverage. Use the [construction and notation](README.md), changing the label graph. The question is whether demanding that *every individual triangle* can be prescribed in a true maximum packing repairs the bounded exchange inference. It does not.

For any $\varepsilon>0$ and prescribed minimum edge codegree, choose an odd $t$ at least that large. The regular, connected, $K_4$-free graphs below have a packing $M$ strictly locally optimal against fractional changes to $c\log |V(G)|$ blocks as before, and satisfy

$$
(3-\varepsilon)|M|<\tau(G)<2\nu(G),\qquad
2\nu(G)=(3qt-1)Nt^2,\qquad |M|=qNt^3.
$$

Every triangle belongs to some maximum packing and is absent from another. Thus the indicator of $M$ agrees with a true maximum on any one specified triangle variable, with a possibly different maximum for each variable.

## Label graph

We need a triangle-free graph $L$ of odd order $q$ with a Hamiltonian cycle and independence ratio below $\varepsilon/3$. To see existence, let $J$ be the label graph of the [first construction](README.md#construction) with independence ratio less than $\min(\varepsilon/6,1/3)$. It is connected, has a perfect matching and contains an odd cycle since a bipartite graph has independence ratio at least $1/2$. Take an odd closed walk visiting all vertices by adding out-and-back detours to that cycle. For a positive integer $h$ insert $h$ out-and-back traversals along each edge of the perfect matching. The cyclic list of visited vertices, omitting the repeated last vertex, is still odd in length and now contains each vertex $v$ exactly $h+c_v$ times, where the $c_v$ are fixed.

Replace $v$ by an independent set of size $h+c_v$ and each edge of $J$ by the complete bipartite graph on the corresponding sets. The resulting graph $L$ is triangle-free by projection. Assign the visits to distinct copies of each vertex in order, giving a Hamiltonian cycle in $L$. An independent set projects to an independent set, so the independence ratio is at most $(h+\max_v c_v)\alpha(J)/(h|V(J)|)$, which suffices for large $h$.

Use this $L$ in the point and block construction. The triangle list, degrees, connectivity, local certificate, and cover lower bound are unchanged. No perfect matching or disjoint maximum independent sets of $L$ were used there.

## Upper bound for packing and cover

A packing with $x$ old triangles and $y$ links consumes $3x+2y\le3|M|$ old edges. Each of the $3Nt^2$ root clones has exactly $qt$ outgoing old edges. Every link uses two of these at its root clone, hence $y\le3Nt^2(qt-1)/2$ since $qt$ is odd. Consequently

$$
x+y\le |M|+y/3\le(3qt-1)Nt^2/2.
$$

For a cover omit, at each point, the outgoing old edges of just one label, using different omitted labels in types zero and one. The remaining old edges suffice, with cost $3(q-1)Nt^3<(3qt-1)Nt^2$. It remains to attain the packing bound.

## Simultaneous matchings at roots

Choose any label $b$ and residue $z$ modulo $t$. In all blocks with label $b$ take exactly the old triangles with $i+j+k=z$. These $Nt^2$ triangles use one outgoing edge at every clone $v_{ij}$, namely the spoke to $(w_b)_{j,s}$ where $s=z-i-j$. This holds in every cyclic type.

Fix $v$ and $j$. The $t$ choices of $i$ index $t$ different shifts $s$. We must give each such root clone a matching on the $qt$ possible successor clones, leaving only $(w_b)_{j,s}$ unmatched. No new edge can occur in two of these matchings. Write a successor clone as $(d,k)$, suppressing $j$ and writing $d$ for its block label. Two clones may be paired whenever their labels are adjacent in $L$.

Choose a matching of $L$ missing only $b$ by deleting $b$ from a Hamiltonian cycle and matching the even path. For shift zero, match the zero coordinates across each such matched label pair. Orient a Hamiltonian cycle of $L$ and for every directed edge $d\to e$ match $(d,u)$ with $(e,-u)$ for $1\le u\le(t-1)/2$. Each label uses its positive residues on the outgoing side, its negatives on the incoming side, and its zero as prescribed. Thus exactly $(b,0)$ is missed.

For each label $d$, choose a residue $\lambda_d$ with $\lambda_b=0$. For shift $s$, translate the coordinates at $d$ by $s+\lambda_d$. This misses exactly $(b,s)$. To check that the matchings share no edge, fix a label pair and order it in its cycle direction when applicable. In the base matching the differences of second coordinate minus first are distinct within the pair. They are drawn from zero and the distinct nonzero values $-2u$, using oddness of $t$. Translation adds the same $\lambda_e-\lambda_d$ to each difference. A resulting edge therefore determines its base edge by its difference and then its shift by either endpoint. Distinct $j$ and distinct roots give disjoint new edges by construction.

This supplies $3Nt^2(qt-1)/2$ link triangles and attains the upper bound.

## Prescriptions and limits

To include any old triangle, choose its label $b$ and its index sum $z$. To omit it, change $b$. To prescribe a link with labels $d,e$, first choose a near-perfect matching of $L$ containing $de$. Indeed, start with a matching missing only $d$ and replace the edge at $e$ by $de$. Take $b$ to be the exposed vertex. The zero-coordinate pair for $de$ can be moved to the two prescribed coordinates at the desired root clone by choosing $\lambda_d,\lambda_e$ independently. Neither is constrained by $\lambda_b=0$. To omit that link, instead choose an old triangle containing one of its spokes and prescribe that old triangle.

The conclusion is limited to one triangle at a time. In a true maximum both upper bounds used above are equalities, so every root clone has exactly one outgoing edge used by an old triangle. Two old triangles using different outgoing edges of the same root clone cannot be prescribed together. Also all old edges are saturated. This companion example fails the pair prescription and edge avoidance properties required of a minimal Tuza counterexample.
