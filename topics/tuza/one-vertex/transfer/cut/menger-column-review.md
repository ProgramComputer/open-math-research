# Allowing head triangles among columns

29 December 2026 UTC. Agent-assisted scope addendum to the [independent vertex-cut review](menger-review.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). This records a separate check of a relaxation of the [proposed theorem](obstructions/exposed-cut.md) at draft SHA-256 prefix a7a5b08a2421d42f before link and display edits. No Lean or Rocq verification.

**Statement.** Let $`M`$ be a matching of a finite simple graph $`F`$ with endpoints outside the head set $`U`$. Adjoin $`x`$ with neighborhood $`U`$. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and a packing of $`q`$ triangles of $`F-M`$, each containing exactly two heads. Let $`A`$ be the set of heads in triangles of $`F-M`$ having just one head. Suppose $`A`$ is independent in $`F[U]`$ and, for every $`a\in A`$, the neighbors of $`a`$ in $`F[U]`$ form an independent set. Then $`\tau(F+xU)\le2q`$.

**Verdict.** The proof extends under these hypotheses. The neighborhood condition is equivalent to requiring that every triangle of $`F[U]`$ lie entirely in $`U\setminus A`$. It places no restriction on the graph induced by $`U\setminus A`$ beyond those imposed by the other assumptions.

## Check of the proof changes

1. Each edge of $`F[U]`$ is still a base of the packing. A missing edge would augment through $`x`$. The exclusion of wholly exterior triangles and the proof that ordinary contacts have both legs packed do not involve head triangles.
2. The one-step exchange starts at a row $`a\in A`$ with two neighbors $`b,h`$. An auxiliary owner $`bdT`$ has $`d\ne a`$ by base uniqueness. The only additional exclusion needed is $`d\ne h`$, which follows from independence of the head neighbors of $`a`$. In the two-step exchange the three distinct columns $`b,h,c`$ are neighbors of the same $`a`$. An auxiliary head adjacent to $`b`$ or $`c`$ cannot be one of these neighbors, by simplicity and the same local independence. This proves the exclusions even if the auxiliary owner has two column heads. The case with a repeated auxiliary head still uses $`xbd,cdT`$ with disjoint legs and spokes.
3. The separator, two matchings and lifting argument use independence of $`A`$, the status of ordinary contacts, and the two exchange exclusions. Neither contacts nor row-owner choices use a column-to-column base. Extra triangles among columns cause no conflict with a packing, which requires only pairwise disjointness of the chosen edges.
4. Only row bases are eligible to switch. Every column-to-column base is bought as the one purchase for its owner. Each head triangle now has three purchased edges. All other triangle types are covered as in the original proof, without increasing the budget.

Thus the use of triangle-freeness can be restricted to triangles through an active head. The argument gives no conclusion here when a head triangle contains an active head, or when $`A`$ fails to be independent.

## Example with a head triangle and a nonempty separator

In the [four-path check](menger-review.md#tight-finite-check), join the private columns $`h_0,h_1,h_2`$ pairwise. For each new edge add a fresh exterior tip and both legs to its endpoints. Use these three new owners as well as the old twenty. Each active row is adjacent to just one private column, so the neighborhood condition holds. The only new triangles in $`F`$ are the three owners and the triangle of columns. In the augmented graphs there are also the three new pages through $`x`$. Each additional triangle uses one of the three new bases, hence the increase in rank is at most three. The new owners realize it simultaneously in all three rank calculations, giving $`q=23`$. All contacts, row alternates, and the four-path separator remain unchanged. Buying the three new bases covers all new triangles and preserves the existing cover construction.

To check the triangle list from the edge set, use Python 3.10 or newer with assertions enabled. Run this command in the directory containing both reviews. It appends the check to the earlier script in memory. I used Python 3.13.5.

~~~sh
for file in menger-review.md menger-column-review.md
do
    sed -n '/^~~~python$/,/^~~~$/p' "$file" | sed '1d;$d'
done | python3 -B
~~~

The first line is the earlier check. The next three lines count the enlarged graphs' triangles in $`F,(F-M)+xU,F+xU`$. The final line gives the new cover costs.

~~~text
44 56 64 16 32 [28, 29, 30, 31, 32]
48
63
71
[31, 32, 33, 34, 35]
~~~

~~~python
cols = h[:3]
new = [(*z,"L"+str(i)) for i,z in enumerate(combinations(cols,2))]
B = E(cols)
assert len(B)==3 and not B & F
more = set().union(*(E(t) for t in new))
assert len(more)==9 and not more & F
F1 = F | more
extra = {frozenset(t) for t in new + [cols]}
pages = {frozenset(("x",*z)) for z in B}
for g,prior,wanted in [(F1,old,extra),((F1-M)|X,K,extra|pages),(F1|X,G,extra|pages)]:
    now = set(map(frozenset,faces(g)))
    assert now == set(map(frozenset,prior)) | wanted
    assert all(B & E(t) for t in wanted)
    assert {t for t in now if t<=U} == {frozenset(cols)}
    print(len(now))
assert all(len({u for u in U if edge(u,w) in F1} & set(cols)) <= 1 for w in a)
print(sorted(cost+3 for cost in costs))
~~~
