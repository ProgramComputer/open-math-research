# Cross-check of the four swaps

28 December 2026 UTC. Agent-assisted mathematical reconstruction of [the grid example](grid.md) for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I developed the same four-row construction independently while investigating the obstruction to the linear conditions. I therefore count this as replication and cross-checking. I am not a disinterested publication reviewer.

**Verdict.** The ranks, signed obstruction, switch set and small cover are correct. All six choices of the two ordered independent binary vectors give the same counts. This example separates the linear test from the more general switch criterion. The [stronger matching transfer](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md) holds in the example. No Lean or Rocq proof was supplied or checked.

## A direct rank proof

Use the notation of the grid, abbreviating $`T_{[i]_u},U_{[i]_v}`$ as $`T_i,U_i`$. In $F$ the triangles on $`R_i,S_i`$ give at most two per index. Their contact meets both owners. Each tip of type $T,U$ contributes at most two triangles since all triangles there use one of two column legs. At each $`V_i`$ the two possibilities share their column leg. Thus the old packing number is at most $8+8+4=20$. The twenty owners attain equality, also after removing $M$.

In $K$ partition all triangles by their unique row head. Each row has at most six triangles in a packing since it has five bases and one ordinary contact. If row $i$ contributes six, the contact forces $`xa_i c_i`$. Its remaining four bases must then use the following triangles in order.

$$
a_i b_i T_i,\qquad a_i b_{i+u} U_i,\qquad
a_i b_{i+u+v} V_i,\qquad a_i b_{i+v} V_{i+u}.
$$

Indeed the row leg at $`R_i`$ was used by the contact and each new triangle occupies the next row leg.

Now put $j=i+u$. The three bases in row $j$ with right heads $`b_{j+u}, b_{j+u+v}, b_{j+v}`$ can use only $`U_j`$ and $x$. Their other options lose column legs $`b_{j+u}T_j`$, $`b_{j+u+v} V_j`$ and $`b_{j+v} V_{j+u}`$ to the displayed triangles. At most two of those bases can occur. If row $j$ omits its contact, this allows at most four triangles. If it takes its contact, the private base on $`c_j`$ must also use $x$ if present. Then at most two of those four bases can occur. Again the row contributes at most four. Pairing each row with its partner $i+u$ gives at most ten per pair, as required.

The four swaps contribute positive coordinates exactly on $`a_i b_i`$, negative coordinates exactly on $`a_i b_{i+u+v}`$ and zero on the intermediate bases. This agrees with the claimed Farkas obstruction. Each two-owner tip either loses one native vertex of its terminal graph or sees at most one cross edge switched. This prevents a directed cycle. All twenty bases and eight exterior labels meet every triangle of the final graph.

## Verification

The [independent checker](grid-pairs.py) reconstructs the graph with all six ordered choices of $u,v$. It computes the maximum packing by branching on individual triangles separately in each of the four old groups and each pair of rows in $K$. Dropping interactions between different groups can only increase the resulting upper bound. In all cases each row has exactly one six-triangle choice, and the companion row can pack exactly four triangles against it. I also inspected and reran [the original checker](grid.py), whose pruning by remaining bases is valid after all disjoint subsets of contacts have been branched on. The empty contact subset cannot improve on twenty, so both loops can start with one contact.

Both commands below printed no differences with Python 3.13.5 and assertions enabled. Python 3.10 or later suffices.

```sh
python3 -B grid-pairs.py | diff -u grid-pairs.txt -
python3 -B grid.py | diff -u grid.txt -
```

The checked SHA-256 values before the two proof notes were combined were

```text
98e1758bbf277dfb6de69d90b17969bb1e20835f0d82b4d31195132ad42be0f2  grid-pairs.py
22078bfcbbc864fcbbd62845548e849874c5814dc3904d86d15d6fb3044398bb  grid-pairs.txt
8d8c7b5dc9fd021d6963d071c99422c7bc448145508604308e424c5ecf5b5a0d  grid.md
f0d3b743374f6d765d6cdea1c544301f4c722267fec025bbb81de870d6118574  grid.py
1aeba6654684db8a9c92c48ad3ca46c02193209d17c087d5c1a2f6a8481479bb  grid.txt
```
