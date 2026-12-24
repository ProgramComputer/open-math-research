# Four residual demands on seven type 3 owners

**Fixed-prescription example.** A valid fixed prescription on seven type 3 owners in a maximum packing can leave $b=4$. This exceeds $\lfloor 7/2\rfloor$. There are no pair demands, and a different prescription gives $b=0$. Thus the example concerns the quantifier “every prescription” in the [small-family bound](../rounding/argument.md). It leaves Tuza's conjecture open.

## Graph and packing

Use digits as vertices. Each owner $X$ in the table has its own new tip $t_X$. Make $X\cup\lbrace t_X\rbrace$ a four-clique. For each integer label $j$ introduce two fresh vertices $p_j,q_j$, using the same pair at every occurrence of $j$. The three entries in a row correspond in order to the three owner vertices. For entry $j$ at vertex $x$ of $X$, add the four-clique on $x,t_X,p_j,q_j$. Add no other edges.

| Owner | Vertices | Labels | Vertex opposite the prescription | Alternative |
|---|---|---|---|---|
| $A$ | $018$ | $0,1,2$ | $0$ | $8$ |
| $B$ | $029$ | $3,4,2$ | $0$ | $9$ |
| $C$ | $034$ | $6,7,2$ | $0$ | $4$ |
| $D$ | $125$ | $9,7,2$ | $5$ | $5$ |
| $E$ | $136$ | $12,13,14$ | $1$ | $3$ |
| $F$ | $247$ | $15,9,6$ | $2$ | $4$ |
| $G$ | $567$ | $18,19,13$ | $5$ | $7$ |

Pack the seven owners and the 21 triangles $xt_Xp_j$. For each repeated label the corresponding digit vertices are distinct and pairwise nonadjacent. Indeed the sets of digits are $\lbrace 8,9,4,5\rbrace$ for label $2$, $\lbrace 0,7\rbrace$ for $6$, $\lbrace 3,2\rbrace$ for $7$, $\lbrace 1,4\rbrace$ for $9$ and $\lbrace 3,7\rbrace$ for $13$. The tips at each fixed label are distinct. Among the digits a tip sees exactly those of its owner, which are pairwise adjacent. Thus among the neighbors of $p_j$ other than $q_j$, the only edges are the listed spokes $xt_X$. The same holds with $p_j,q_j$ interchanged.

Hence the 21 attachments meet in edges only along repeated label edges $p_jq_j$. The packing is edge-disjoint. Each attachment is a unit, and any clique of size at least four containing a label vertex is one of the attachments. All edges on the digits and tips are packed, so no unit lies entirely on those vertices. This makes the seven given owners exceptional of type 3, with every spoke packed.

The triangles outside the units are the seven owners, the pages $xyt_X$ with $xy$ an edge of $X$, and the five demands

$$
012,\qquad 013,\qquad 024,\qquad 156,\qquad 257.
$$

Indeed distinct tips are nonadjacent, and testing digit triples against the seven owners gives exactly the five additional triangles. There is no pair demand. Both prescriptions in the table therefore meet all pair demands. The first leaves the last four demands, which are edge-disjoint, so $b=4$. The alternative meets all five demands, and each of its prescribed edges is opposite a spoke with a repeated label.

## Why the packing is maximum

Take an arbitrary packing. For each label $j$ let $h_j$ count spokes of label $j$ used by pages in this packing. Each affected attachment needs $p_jq_j$ to supply a triangle, since it must avoid its spoke. Thus at least $\max(0,h_j-1)$ of these attachments are empty. Delete pages until their used spokes have pairwise distinct labels. Each deletion can remove a repeated occurrence, so the number of deletions is at most the number of empty attachments. Since each attachment holds at most one triangle, it suffices to show that at most seven triangles outside the attachments remain after these deletions.

An owner is **represented** if its own triangle or one of its pages remains. These four choices pairwise share edges. An owner touched by a packed demand can be represented only by a page. If the demand uses $xy$ in $X=xyz$, such a page must use the spoke at $z$. We say this forces its label when $X$ is represented. We count at least one distinct unrepresented owner per packed demand.

* If $156$ is packed, $E$ and $G$ both force label $13$, costing at least one of them. We use neither in any later count.
* If $012$ is packed, it excludes $013$ and $024$ by shared edges. Both $A$ and $B$ force $2$, costing one. If $013$ is packed without $024$, then $A,C$ force $2$, again costing one. If both $013$ and $024$ are packed, $A,B,C$ all force $2$, costing two.
* Unless $024$ is packed without $013$, a packed $257$ costs a further owner from $D,F$, which force $9$.

It remains to consider $024$ without $013$ or $012$. Now $B$ forces $2$, $F$ forces $6$, and $C$ needs $7$ together with either $2$ or $6$. Thus at least one of $B,C,F$ is absent. If $257$ is also packed, $D$ needs $9$ together with either $7$ or $2$, and $F$ forces both $9$ and $6$. If $F$ is represented, $D$ is absent and so is at least one of $B,C$. If $F$ is absent, $B,C,D$ cannot all be represented because $B,C$ force $2,7$ respectively. Either way at least two are absent. The separate count for $156$ still applies.

The represented owners and packed demands therefore contribute at most seven triangles. The original packing has size at most $21+7=28$, attained by the construction.

## Reproduction

Use Python 3.10 or later with assertions enabled. The [checker](seven.py) reconstructs all units from the graph and packing. It enumerates each packing of outside triangles in increasing index order. It extends each with one triangle for each unused spoke and one for each distinct label of used spokes. The former can use $xt_Xp_j$, and the latter can use $xp_jq_j$ in one affected attachment per label. The empty-attachment bound proves optimality of these extensions.

Run in this directory with Bash and diff.

```sh
python3 -B seven.py | diff -u seven.log -
```

Expect no differences from the [recorded output](seven.log). The graph has 45 vertices, 140 edges and 117 triangles. The checker tests 199,742 outside packings. There is no Lean or Rocq verification.
