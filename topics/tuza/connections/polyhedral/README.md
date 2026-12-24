# Two terminal stars and the integer packing polytope

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Proposed polyhedral argument.** The separate [two-terminal theorem](../../star-exchange/README.md) establishes both single-spoke choices and the four-coordinate distance bound in Lean. The polytope, connected exchange and coupling arguments below await independent review and have no Lean or Rocq verification. No priority claim.

[Tuza's target](https://doi.org/10.1007/BF01787705) is $\tau\le 2\nu$ for a finite simple graph, with minimum triangle edge cover and maximum edge-disjoint triangle packing.

## A necessary failure of symmetric exchange

Suppose $G$ fails with the fewest edges. Write $k=\nu(G)$. Buying back any deleted edge and using minimality gives $\tau(G)=2k+1$. Fix any edge $uv$ and put $H=G-uv$. For each common neighbor $x$ let $B_x=\lbrace ux,vx\rbrace$. Both $H$ and $H-B_x$ are tight, with cover numbers twice their packing numbers $k$ and $k-1$, respectively. Indeed deletion costs at most one and three cover edges respectively. A packing after deleting the triangle extends by that triangle, giving the second upper bound. In either tight graph every single edge can be avoided by a maximum packing and every single triangle can be prescribed. Deleting one or three edges costs at most zero or one packing unit, respectively, by the same cover comparison.

Project the maximum packings of $H$ onto the used edges in the two stars at $u,v$. Denote this set of binary vectors by $F$. Each star has even weight since a triangle at a terminal uses two spokes there. For **every** tip $x$ the inequality

$$
p_{ux}+p_{vx}\ge 1
$$

is valid on $\mathrm{conv}(F)$, since otherwise we could append $uvx$. Its equality face has vertices of both types $(0,1)$ and $(1,0)$ by single-edge avoidance. It has an edge joining opposite types. Indeed slice the face at $p_{ux}=1/2$ and take a vertex of this nonempty slice. The smallest face containing that vertex has dimension one, since dimension zero would give an integer coordinate and dimension at least two leaves a nonzero direction of motion in the slice. This edge changes at least two entries in each row by parity.

The symmetric exchange axiom for a delta-matroid would let us start at the $(1,0)$ endpoint, designate $ux$, then toggle it and at most one other differing coordinate to obtain a feasible vector. Parity forces the other coordinate in the same row. The result would have $(0,0)$, impossible. Thus even this restricted exchange for one tip suffices to contradict minimality. The matching delta-matroid theorem ([Moffatt, Delta-matroids for graph theorists, Theorem 11.2](https://doi.org/10.1017/9781108649094.007)) concerns vertex sets inducing graphs with perfect matchings. Here row matchings require simultaneous edge-disjoint realizations with the exterior packing.

Choose endpoint packings minimizing their symmetric difference. In the bipartite graph on their noncommon triangles joined for sharing an edge there is exactly one component. Each component has equal counts on both sides by maximal cardinality. Switching it gives a packing, and switching its complement gives another. Their projected midpoint is the midpoint of the exposed edge, so both binary projections are endpoints. A proper component would therefore shorten the chosen difference. When the common neighborhood is independent this connected exchange must involve an exterior triangle, since a triangle at one terminal could conflict directly with a triangle at the other only through an edge between common neighbors.

## Obstruction to weakened hypotheses

[obstruction.py](obstruction.py) gives a graph $H$ with nonadjacent terminals $1,3$ and independent common neighborhood $\lbrace 7,8\rbrace$. Both tip inequalities hold. All single-edge avoidance and triangle prescription tests pass in $H$ and in each $H-B_x$. Restoring the missing edge increases $\tau$ by one while leaving $\nu$ unchanged. Thus these tests are insufficient. Tightness fails. Run `python3 obstruction.py` with assertions enabled. The program lists triangles directly, branches on including or omitting a triangle for packing, and tries each edge of an uncovered triangle for covering. The expected $(\nu,\tau)$ pairs are $(6,7),(5,7),(5,7),(6,8)$.

## A different sufficient condition

The [boundary lemma](../duality/README.md) suggests a way to use the missing equality. For independent terminals in a tight graph ask for a maximum packing and minimum cover such that **all packed terminal spokes are paid**. For $H$ this would suffice. A minimum cover must leave both spokes at some tip unpaid since otherwise it covers $G$. Those spokes would be free for appending $uvx$.

For $G-E(abc)$ with three terminals the same condition suffices. Each base must have an unpaid two-edge path, else buy the two other bases. If no two paths from distinct books have distinct tips then all use one tip, so one spoke and the opposite base suffice. Otherwise append the two corresponding triangles. This uses the setting of [Shi's path assertion](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7864-L7911) and [Magicalliuning §6](https://gist.github.com/Magicalliuning/3a38273c2bfae8c5ea9998a1a2f754f4), without assuming either open step.

### Exploratory scan

Run the [terminal tests](test.cpp) and the [witness search](find.cpp) in this folder. They use [Brendan McKay’s graph6 data](https://users.cecs.anu.edu.au/~bdm/data/graph9.g6), curl and a C++17 compiler supporting GCC or Clang bit-count intrinsics. The input has SHA-256 digest `839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123`.

```sh
curl -fsSL https://users.cecs.anu.edu.au/~bdm/data/graph9.g6 -o graph9.g6
c++ -O3 -std=c++17 test.cpp -o test
./test < graph9.g6 | tail -5
c++ -O3 -std=c++17 find.cpp -o find
./find < graph9.g6
```

The search reports `HCZLf~}` with terminals 3 and 1. The Python check above verifies the resulting example independently of the search. Among 274,668 inputs the scan retains 65,248 nonempty graphs with every edge on a triangle, including seven tight graphs. Enumerating maximum packings and testing the residual cover budget finds no failures in 63, 160, 137 and 75 independent terminal subsets of sizes one through four. The second failure column has counts 24, 73, 42 and 20. It tests the stronger demand that deleting the packed spokes drop the packing number by half their count. This already fails at one terminal of $K_5$. At least two spokes are packed since the opposite $K_4$ packs one triangle. Deleting two spokes $01,02$ still permits $034,123$. Deleting all four leaves a triangle.

## Screening

Queries on 2026-12-24 included `triangle packing odd Tuza polyhedral fractional clique`, `delta matroid matchable vertex sets graphs matching polytope projected odd sets`, `site:github.com Tuza tight deficit marked spokes avoid cover Xu Shi terminal packing` and `site:x.com Tuza triangle packing proof 2026 cover`. Web indexing is incomplete and no decisive X result surfaced. [Xu's tight profiles](https://github.com/lucasxx16/tuza-research-notes/blob/abc7b4ed25b73d0ffe419b204931fe1d73a5e7d7/mad8/round5/D/equality_boundary_profiles.txt) and [the localized flow method](https://gist.github.com/Magicalliuning/f1ba2afda72f22b8a3ea6f6648bc20a3) are relevant precedents. Can tightness itself rule out these simultaneous mixed exchanges or force one coupled packing and cover?
