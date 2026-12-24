# Blind review of the rainbow matching counterexample

**Judgment — pass, 24 December 2026.** The proposed example disproves the exact abstract question R. The manuscript gives a complete proof. Lean proves the negative answer from the stated graph and weight conditions. I found no mathematical or formal gap in that claim. Tuza’s triangle packing and covering conjecture remains separate.

This was an agent-assisted blind review. I read the anonymous manuscript and reconstructed the graph before examining the supplied Python and Lean files. I did not participate in developing the argument or consult earlier verdicts.

## Source and reconstruction

I compared the claim with AI Math Experiments, [Further Investigations of Tuza’s Conjecture, §6, R](https://github.com/pappa211/ai-math-experiments/blob/e93e3c8b5a04b561190d02dd4c6092bc0903b1bf/papers/tuza-further-investigations/main.md#L520-L528), dated 1 November 2026, and the [formulation note](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-10/notes/RAINBOW_FORMULATION.md). R permits disconnected graphs and zero weights. A vertex cover must meet every edge, including edges of weight zero. Only vertices count as cover choices.

I reconstructed each square as the complete bipartite graph between the even and odd vertices of four consecutive labels. The two perfect matchings carry separate colors, private to that square. In each eight-vertex block the join from first to second square exchanges the two binary digits of a local label in $\lbrace 0,1,2,3\rbrace$. The eight joins and the last edge on the two remaining vertices share one color. This gives 25 distinct edges on 18 vertices, with no loops. Every color class is a matching. A triangle crossing a join would use two joins at one vertex, which is impossible. The squares and the final edge contain no triangle.

The sixteen square edges have weight $1/2$ each, the joins have weight zero and the last edge has weight one. Each vertex and each of the nine colors has total weight one.

A four-vertex cover of a block would select two opposite vertices in each square. The omitted pair in the first square forces both of its mates in the second. Exchanging the binary digits sends an opposite pair to adjacent vertices, which cannot cover that square alone. The proposed five-vertex block cover works. The two blocks and the last edge therefore require exactly eleven vertices. In a rainbow matching, each square contributes at most one edge. The shared color contributes at most one over the entire graph. One edge from each square and the final edge attain five, so $11>2\cdot5$.

I independently tested all vertex triples, incident colors, and exact rational loads. Scanning all $2^{18}$ vertex subsets gave 128 minimum covers of size eleven. Counting rainbow matchings by excluding an edge or selecting it and deleting all its endpoint and color conflicts gave 768 maximum matchings of size five. The supplied `python3 example.py` also returned the two optimum sizes.

## Formal coverage

I checked `RainbowQuestion.lean` against R and read `Squares.lean` and `CoverBound.lean` against the reconstruction.

- `Rainbow.R` quantifies over finite sets of natural-number vertices, finite sets of endpoint and color triples, and all real weight functions on triples. Every finite vertex set and every used palette admit such labels. A weight function on the edge set extends arbitrarily outside it. Unused colors have zero load.
- `Simple` orders both endpoints strictly, checks membership, and gives uniqueness for each endpoint pair. Thus `TriangleFree` needs only the pattern $ij,jk,ik$ with $i<j<k$. `Proper` requires distinct edges of the same color to have disjoint endpoints.
- `Feasible` requires nonnegative weights on every edge, unit sum at each vertex and at most one per used color. The proof checks integer loads of two, then proves the real sums by division by two.
- `IsVertexCover` selects a subset of the vertex set meeting every edge. `IsRainbowMatching` selects a subset of the edge set and rules out both endpoint and color conflicts. The existence of such a pair with $|C|\le 2|M|$ is equivalent to the extrema comparison because both finite families are nonempty and attain their extrema.
- `packingBound` injects every rainbow matching into five slots. `twisted` checks the twelve edge clauses on all 256 block assignments. The two applications and the last edge give `coverBound` for every cover. The final theorem applies R to this feasible graph and contradicts the two bounds.

I rebuilt all three modules in the listed order with Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and the supplied mathlib environment. The command for each was `lean -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean"`. Reimporting `CoverBound` confirmed `Rainbow.disproof : Rainbow.Disproof` with `Rainbow.Disproof` defined as $\neg$ `Rainbow.R`. The axiom report listed only `propext`, `Classical.choice` and `Quot.sound`. This review covers a Lean rebuild and statement inspection. Independent kernel replay is a separate publication check.

The formal proof uses the necessary one-sided bounds. The manuscript supplies the attaining examples, the positive-weight extension and the discussion of graph representations in prose. I checked the extension independently. For $s\ge 3$ the common color has load $4s/(8s)=1/2$, each square color has load $1-1/(8s)$, and the cover exceeds twice the stated matching bound by $s-2>0$.

## Scope and exposition

The manuscript is readable independently of the code. The comparison with [Kelk and Stamoulis, §3.2, Figure 1](https://arxiv.org/pdf/1801.07937v3#page=10) explains why the choice of joining edges matters. In their ring, vertices numbered one and three in each square cover the joins. The change in the manuscript breaks that cover argument. The displayed edge list and the small explicit witnesses make the proof easy to check. I found no exposition issue requiring revision.

The [path closure rule](https://github.com/pappa211/ai-math-experiments/blob/e93e3c8b5a04b561190d02dd4c6092bc0903b1bf/papers/tuza-further-investigations/main.md#L593-L599) follows by completing the fourth triangle on the two tips and the other endpoint of the repeated color edge. The path $4,0,1,6$ has colors $8,0,8$ and no closing edge. This rules out the complete triangle representation. In addition, the original triangle cover may use edges represented by colors. Neither the example nor the formal theorem disproves Tuza’s conjecture.
