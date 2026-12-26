# Exterior triangle packings at sealed four-cliques

**Reviewed partial results for [Tuza’s conjecture](https://doi.org/10.1007/BF01787705).** [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) remains open. **⬜ None** in Lean or Rocq. ProgramComputer used OpenAI Codex for proofs, computations and independent agent-assisted reviews. No priority claim.

Let $G$ be a finite simple graph. Choose $p$ edge-disjoint four-cliques. In each one choose two opposite edges lying on no triangle outside the clique. Call these edges diagonals and the four remaining edges sides. We call the chosen cliques squares. Suppose some **maximum** packing $P$ of $b$ edge-disjoint triangles uses only triangles outside all the squares.

- [Theorems 1–4](obstruction.md) and [strictness](equality.md) give $22p<15b$ for $b>0$. They impose no further restriction on the other edges.
- A sharper target is $p\le2b/3$. If the edges of $P$ also include all sides and all edges of all exterior triangles, a random cut gives an expected cover cost of at most $3b/2+3p/4$. The sharper target then gives [strict Tuza](arrays.md#5-the-cover-consequence) for $b>0$. The universal packing estimate alone falls short.
- [Theorem 5](arrays.md) gives a saving below two thirds when the exceptional components are separated as specified there. [Theorem 8](deletion.md) permits deleting selected links to destroy triangles. [Theorem 10](tight.md) handles equality in a matching bound.
- [Theorem 9](reserve.md) and [Theorem 12](overlap.md) obtain two thirds when the remaining owners admit a certain partition. The last proof permits arbitrary overlap between the exceptional components. It applies in particular if the graph $F$ of remaining links outside exceptional squares has a triangle factor or has independence number exactly one third of its order. [Corollary 13](overlap.md#6-a-criterion-on-f-alone) gives the reduction.

The useful distinction is between occupied sides and **opposite pairs** of occupied sides. One can add a face in every square with no doubly occupied opposite pair. Keeping carefully chosen members of $P$ can therefore produce too many packed triangles. Four-clique components in the resulting conflict graph obstruct a direct three-color argument. Each such component forces a twelve-vertex array in the original graph. The later proofs use both its rows and its columns.

## Review record

The [initial cover calculation](square.md) failed to give a nonempty case. The [first review](square-review.md) explains why and gives a matching argument used in the new packing bound. See the independent checks of [the strict bound](obstruction-review.md), [the array calculation](arrays-review.md), [the three extensions](extensions-review.md) and [the overlap argument](overlap-review.md). The [reviewed drafts](https://github.com/ProgramComputer/open-math-research/tree/05998f2937b298f2dd552878b1f22d231ddc4dc8/topics/tuza/connections/owner-covers/projection) preserve the hashes used in these reports. Review status and mathematical typesetting have since been updated.

## Reproduction

From this directory use Python 3.10 or newer with assertions enabled. No third-party packages are required.

~~~sh
set -e
for name in check square-audit obstruction-review array-check arrays-review \
            tight-check extensions-check port-check overlap-review
do
  python3 -B "$name.py"
done
~~~

All scripts should exit successfully. Compare the three producer outputs with [array-check.log](array-check.log), [tight-check.log](tight-check.log) and [port-check.log](port-check.log). The last independent check covers 117,649 cases grouped by 4,096 boundary patterns. These finite checks support specific steps in the proofs. They do not test the general conjecture.
