# Next bottleneck: an octahedral link next to degree eleven

The arbitrary codegree-four pair experiment is not itself an advance toward a minimal counterexample: its endpoint links have order-five components, already excluded by Kandasamy Lemma 3.4 without a maximum-degree bound. Preserve the exact negative example as a warning about missing hypotheses, then use the existing structural conditions.

For a minimal counterexample with maximum edge-codegree four and maximum degree eleven, Puleo's conditions make a degree-six vertex $x$ have octahedral link $K_{2,2,2}$. The order-five component exclusion makes every link connected at this degree bound: two components of order at least six would require twelve neighbors. Existing arguments handle a neighbor $u$ of degree eight, nine or ten. The remaining degree-eleven case has six private neighbors, instead of five.

Label $x=0,u=1,w=2$, with $u,w$ opposite in the octahedron, and common set $C={3,4,5,6}$ inducing $K_{2,2}$ with parts ${3,4}$ and ${5,6}$. Put $B=N(u)setminus(Ccup{x})$, so $|B|=6$. Each $cin C$ has at most one neighbor in $B$, since its degree in the link at $u$ is already three. Each component of $G[B]$ must contact $C$ by connectivity.

## Perfect-matching case

This case has a direct pair reduction. In the core take the four edge-disjoint triangles

$$
S_0={x35,x46,u36,u45}
$$

and the six cover edges

$$
X_0=E(C)cup{xu,xw}.
$$

They cover all core triangles through $x$ or $u$, and every spent edge outside ${x,u}$ is in $X_0$.

If $G[B]$ has a perfect matching $M$, add its three triangles at $u$ to $S_0$. There are at most four contact edges from $C$ to $B$, so some $bin B$ has no contact. Add $M$ and every spoke $ub'$ except $ub$ to $X_0$.

The packing has seven triangles and the cover has $6+3+5=14$ edges. Any triangle at $u$ involving $B$ is covered unless it uses the omitted spoke. For a triangle $ubb'$, either $ub'$ is selected or its link edge is the matching edge already selected; a contact triangle using $b$ cannot occur. Every spent edge outside the marked pair belongs to $E(C)cup M$, which is selected. Thus the pair reduces. Optional edges from $w$ to $B$ lie in no triangle through the marked pair and cannot invalidate this certificate.

The main unresolved local regime is therefore matching number at most two in $G[B]$. A matching of size two leaving two noncontact vertices unmatched is also sufficient: omit both of their spokes. They are independent by maximality of the matching, giving six packed triangles and twelve cover edges. This is a sufficient condition only, and does not classify the remaining graphs.

**Review point:** analyze the six-vertex matching-deficiency patterns and at most four contacts, applying WKE witnesses and exact pair certificates. Continue if these close the remaining degree-six-neighbor reduction; do not enumerate unrelated degree-eleven endpoint pairs.

These are research deductions, not a completed degree-eleven theorem or a new claim for any externally covered degree range. No Lean/Rocq coverage is claimed.

## Exact residual screen (exploratory, independent review not requested)

The script `code/octahedral_private.py` enumerated every private graph $B$ on six vertices up to isomorphism with maximum degree four and matching number at most two, with all four labeled contact choices (none or one private neighbor per common vertex). It retained connected neighbor links with degree at most four. Of 39,552 such patterns, 14,636 admit the two-unmatched-noncontacts certificate, and 24,200 have a WKE neighbor link. The remaining 716 labeled patterns reduce to 56 orbits under private-graph automorphisms and symmetries of the common four-cycle (`code/octahedral_orbits.py`). They involve sixteen private graph types. These counts are **not** certificates that the 56 residual cases reduce, and are not part of the reviewed partial theorem.

Reproduce from the repository root:

```sh
python3 topics/tuza/code/octahedral_private.py --geng /absolute/path/to/geng --output topics/tuza/results/octahedral-private-screen.json
python3 topics/tuza/code/octahedral_orbits.py topics/tuza/results/octahedral-private-screen.json topics/tuza/results/octahedral-private-orbits.json
```

**Subsequent result:** exact pair certificates were found for all 56 orbits. The complete proposed local lemma and its reproduction commands are now in [octahedral-neighbor.md](octahedral-neighbor.md). A fresh independent audit is checking the finite reduction and certificates.

**Next concrete question / owner:** the main agent must extend the selected-edge reduction for maximum codegree four once all vertex degrees are at least seven. The octahedral-neighbor lemma addresses the low-degree obstruction; it does not handle the new endpoint degree pairs involving eleven. Preserve the edge-selection hypotheses and the bounds needed for ambient safety. No larger subcubic-link census is proposed.
