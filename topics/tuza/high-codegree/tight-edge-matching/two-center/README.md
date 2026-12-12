# Literal reductions at 704 configurations with a second tight edge at either endpoint

Fix an edge $uv$ with five common neighbors inducing $K_{2,3}$, in a graph of maximum degree at most eleven and book number at most five. Call an edge tight if it lies in five triangles and its common neighbors span six edges. Let $B$ be the independent part of size three and $A$ the independent part of size two. The finite records here apply to exact two-center neighborhoods in the supplied 100,119-row survivor catalogue. Among them, 712 canonical pairs have another tight edge incident to $u$ or $v$. The second edge may lead to a private neighbor. The [literal certificates](witnesses.jsonl) give reductions for 704. The [remaining eight pairs](unresolved.json) require separate arguments.

This is an agent-assisted reconstruction of the mixed-template trace. It verifies the literal graph reductions separately from the algorithm that computed the trace's local prices. It does not certify the completeness of the upstream two-center catalogue. No Lean or Rocq verification is claimed.

## Selection and literal proof

The centers have labels $0,1$. The triple $B$ has labels $2,3,4$ and $A$ has labels $5,6$. The two private vertex sets occupy slots $7$ through $11$ and $12$ through $16$, respectively. Each site row consists of the private graph's ten-bit mask and five masks of private contacts, in tip-label order. Edge bits are in lexicographic order on unordered pairs.

For each original center $c$ and each neighbor $t$ other than the opposite original center, scan the complete link at $c$. The neighbors of $t$ in that link form the entire common neighborhood of $ct$. Its size must equal five and it must span exactly six edges for the new spoke to be tight. The checker scans the complete neighborhoods in their local representation and checks the result directly in the assembled two-center graph. Among the 712 pairs, 701 have a single additional tight spoke to a shared tip only, four have two such tip spokes, four have both a tip spoke and a private spoke, and three have just a private spoke.

The three cases detected only by the private-neighbor test have original indices 3779, 17670 and 17671. The first has the additional spoke $(0,11)$. The other two have $(1,16)$. All three have literal packing and cover certificates. The 701 positive records in the earlier shared-tip subcase are retained verbatim as records in this expanded file.

Each positive record gives the original zero-based index, both labelled site rows, a list of edge-disjoint triangles $P$ and selected edges $X$. The checker verifies every packed and selected edge and tests every triangle meeting either center. All packed edges outside $X$ are center spokes, and all centered triangles meet $X$. Each centered triangle in the ambient graph appears in its center's complete link. Therefore every ambient triangle touching a packed edge outside $X$ meets $X$. Delete $X$ and those packed spokes. A packing extends by $P$ and a transversal extends by $X$. For all 704 records $|X|=2|P|$. The numbers having 9, 10, 11, 12 and 13 packed triangles are 33, 199, 272, 163 and 37.

## Replay

```sh
python3 verify.py
python3 verify.py --catalogue /path/to/triangle_edge/survivors.json
```

The [standalone checker](verify.py) needs only the Python standard library. It verifies the embedded site pairs are distinct canonical representatives under the 12 tip permutations preserving $K_{2,3}$, the independent permutations of both private sets and the interchange of the two centers. The optional catalogue argument checks the exact original indices and labelled rows, and checks that the embedded 712 are precisely the pairs selected from the source.

The [reconstruction program](reconstruct.py) uses the exported core and two rim masks of each successful trace. It recovers an edge-disjoint partition of the packed core. At each private site it independently enumerates noncenter packed triangles and then finds the remaining centered triangles by a weighted matching. This produced literal witnesses for all 521 distinct local requests. To regenerate them, supply the root containing the producer's `triangle_edge/` and `mixed/` folders and an existing output directory.

```sh
python3 reconstruct.py /path/to/producer-root /path/to/output-directory
```

| Input or artifact | SHA-256 |
| --- | --- |
| Original survivor catalogue | `0ff704cc7f2665100dfdd03161bfda4f1dcb5be8eab2bfe4f44096fae40d7838` |
| Producer core basis | `7958ed753495dcd57bbfadca46d84d06183bde13c5207d81dbdea8cec8d4477d` |
| Mixed result trace | `a44edae5eb09ac95374e4835f1930c10270486f28f9573c1e8ca394ad7d95df5` |
| 704 literal certificates | `20e736c6f5c37288ab9de0ee55eb01cf849de4a1f632e1a35caed5ec15d97265` |
| Eight other original pairs | `b92545c83a9472ffac2f8c0ef2200a1a512a8984818d2d6920d193cc00d45396` |
