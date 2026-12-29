# Independent review of the crown and restoration reduction

29 December 2026 UTC. Agent-assisted mathematical review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked [core.md](../../core.md), [core.py](../../core.py), [core.txt](../../core.txt) and the use of the earlier [rank exchanges](../../../heads/REVIEW.md#2-rank-exchanges). The [input digests](inputs.sha256) identify the versions reviewed.

**Verdict.** The residual inequality, the exclusion of an internally active opposite leg and the two possible shapes of opposing residual requests pass. The last two conclusions hold without the earlier routing and witness tests. The rank-21 example shows why $\delta\le s$ needs a choice of steps or an additional argument. The inequality itself is valid even when $s$ is negative. This conditional transfer does not resolve Tuza's conjecture. No Lean or Rocq verification.

## 1. Hypotheses and the comparison

Take a finite simple graph $F$, heads $U$, a matching $M$ outside $U$ and a fresh vertex $x$ with neighborhood $U$. Triangle packing uses edge-disjoint triangles and covering uses edges. Require a packing of $q$ triangles with exactly two heads in $F-M$, and

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Require that at most one leg of each exposed native occurs in internal ordinary contacts. An internal ordinary contact has one head and an exterior edge outside $M$ with both endpoints incident to $M$. The source [path construction](../../paths.md#1-reduction-to-a-graph-on-the-heads) used a stronger restriction on contacts with an unexposed partner. The present argument pays for those contacts explicitly. It needs neither that restriction nor the exceptional-tip and paired-support exclusions.

Every head edge is the base of a native. Otherwise that edge and its two spokes augment in $(F-M)+xU$. An exterior triangle or a contact with no packed leg augments in $F$. An ordinary contact with just one packed leg augments with spokes by moving the owner of that leg to the spoke triangle on its own base and adding the contact. Hence every ordinary contact has two packed legs. These arguments need no one-leg assumption.

The designated matching labels are distinct, so at most one owner is blocked at each tip. In a displacement the second leg differs from both target legs by the alternate and base conditions. Its owner, when present, is unblocked. Distinct target tips give distinct displaced owners. The $p$ alternates use distinct bases of omitted natives, which is the crucial simultaneous requirement for a cycle of steps. Their legs avoid designation legs, all surviving listed entries and other selected alternates. In particular a displaced owner can supply the base of a different step without losing its listed leg to that step.

There remains at most one listed leg per tip. Each row edge uses two listed legs and an ordinary exterior label. Two distinct row edges cannot use that same label. Every matching of row edges is therefore compatible with the designated contacts, the selected alternates and the undisturbed natives. If $h$ owners are blocked by $w$ designations and $D=h-w$, the count is

$$
w+q-h-(p-g)+p+m=q-D+g+m=r.
$$

The graph $R$ on the listed legs is triangle-free, since a triangle would give an exterior triangle on the three tips. The common payment $C$ must meet every one-head contact outside $R$, even if a displacement removed a useful active leg. When all labels admitting hard contacts are designated and there are no steps, every remaining matching contact uses an unblocked active leg. Every internal contact between blocked owners uses both remaining legs, putting it in $R$. Thus the example bound $c\le q-D$ follows if external contacts fit the stated unexposed budget. The theorem does not require that budget.

## 2. Crowns

In a crown, $I$ is independent, $P=N(I)$ in the current graph and a matching from $P$ into $I$ saturates $P$. Every removed edge touches $P$. Any matching uses at most $|P|$ removed edges, and a matching on survivors combines with the specified one. Any vertex cover pays at least $|P|$ removed vertices and must still cover the survivors. Taking $P$ and an optimal cover of the survivors attains equality. This proves both exact differences.

Suppose some nonempty independent set has at most as many neighbors as vertices. Take one of least size. If a subset $P'$ of its neighborhood fails Hall's condition into $I$, delete its neighbors in $I$. At least one vertex is deleted, and fewer than $|P'|$ are deleted. The remaining independent set has more than $|P|-|P'|$ vertices and at most that many neighbors. This contradicts minimality. Hence such a set contains the required certificate for a crown. At termination all nonempty independent sets expand strictly. In particular every surviving vertex has degree at least two.

The total crown cost is $d$, giving $m=d+m_0$ and initial row cover number $d+b_0$. For a matched edge in a maximum matching of a nonempty residual row, distinct unmatched neighbors at its two ends would augment it, and a shared unmatched neighbor would give a triangle. One endpoint can therefore be omitted from the cover by matched vertices. Summing this saving once per nonempty row gives $b_0\le2m_0-k$.

## 3. Restoring missed alternates and computing the bound

Each residual vertex represents a different native base, by uniqueness of the list entry at its tip. Dropping that base costs one displayed leg and saves one base. A residual vertex supplying a step retains both, so the number $e$ of these exceptions is at most $p$. The $k$ spokes meet all spoke triangles on dropped bases. A vertex cover of that initial base graph gives an alternative choice of spokes.

Every missed alternate uses a dropped base. Restoring the base and deleting its own leg purchase costs zero. Purchases must be tracked by reason so a permanent purchase of the same edge persists. The restored native and its spoke triangle meet the restored base. Other natives use different legs. The process terminates because the number of dropped bases decreases strictly. Only edges of $R_0$ with both endpoints restored can lose every purchase. Buying a vertex cover of $R_0[Z]$ therefore costs at most $\delta$. If some such edges are already met by $C$, the actual cost can be smaller. Each missed head triangle lies on the final dropped bases $J$. These bases were omitted in the comparison and never supplied a step. Consequently a packing of $J$ combines with the comparison, proving $r+\nu(J)\le q$.

The cover bounds are $q+c+d+b_0$ and $q+c+d+p+k+e+\delta+\tau(J)$. Substituting $r=q-D+g+d+m_0$ gives the exact identity

$$
\begin{aligned}
4q-2\nu(J)-s
&=2(q+c+d)+b_0+p+k+e,\\
s&=(2m_0-b_0-k)+(p-e)\\
&\quad+2(q-D-p+g-c)+2(q-r-\nu(J)).
\end{aligned}
$$

Thus $2\tau(F+xU)\le4q+\tau(J)-2\nu(J)+\delta-s$. Only the third summand of $s$ can be negative. With $c\le q-D-p+g$ all four terms are nonnegative. For a nontrivial edge-minimal counterexample the proper head subgraph satisfies $\tau(J)\le2\nu(J)$. If $\delta\le s+1$, integrality gives $\tau(F+xU)\le2q$, and $\nu(F+xU)\ge q$ suffices for the contradiction. This last implication uses the smaller-graph hypothesis.

## 4. Opposite activity

Every residual vertex has at least two residual neighbors with distinct outside heads. For an alternate $abT$ of $abR$, at most one neighbor is dirty, since the owner of $bT$ determines its partner. Any clean neighboring witness $aRS$ has $S\ne T$. Otherwise $bRS$ activates $bR$ as well as $aR$. This contact is internal, so the weaker one-leg hypothesis suffices. Exchange 2 then forces $aT$ packed. In the proposed augmentation a possible owner of $bT$ can be moved to its spoke because its other head is neither $a$ by base uniqueness nor $h$ by cleanness.

If the owner is $acT$ and $cTV$ is internal with partner $cdV$, equality $d=b$ activates both legs at $cdV$ via $bTV$. For a clean partner $h\ne d$, exchange 3 applies. Its ordinary labels differ because the witness avoids $T$, and the spoke bases $ah,cd$ are disjoint. The only obstruction is an owner $dbT$. This would again activate both legs of $cdV$ via $dTV$. Both contacts at issue are internal. No restriction on contacts with an unexposed partner was used.

Thus every clean partner is the same $d$. A second residual neighbor must be dirty with base $aj$ and native $bjT$. Its other residual neighbor gives a clean witness for $ajT$. Repeating the argument forces that neighbor to be the original $ad$ owner. The resulting triangle in the residual row is impossible. This proves Lemma 3 even for vertices whose base supplies a step.

## 5. Two opposite families

At a receiver $acT$ with residual alternates from both rows, Lemma 3 makes both receiver legs internally inactive. Neither is a residual row vertex. Thus the outside heads of the two witness families avoid both $a$ and $c$. This is also a useful way to explain the base-uniqueness step in Theorem 4. The two families use different ordinary labels, since a common label would require two entries at the same tip. Disjoint outside edges would give exchange 4. In that exchange the only additional crossed conflicts are the owners $bkT$ and $dhT$ in the source notation. Using the alternate at the crossed partner removes the conflicting spoke and still gains one. The two clean conditions exclude the uncrossed conflicts. Hence the families are cross-intersecting.

In a star with center $u$, an incoming head $v\ne u$ would have only the one clean neighbor $u$. Its dirty neighbor $w$ is incoming too, so has a clean edge to $u$. This makes a triangle. Consequently only the center is incoming. It has at least two neighbors outside the incoming set. An opposite edge avoiding $u$ must meet two such neighbors and cannot contain an incoming head. This proves the common singleton case.

Otherwise each triangle-free family has a disjoint pair. Each opposite edge must meet both edges of the pair. The disjoint pair on the other side therefore has exactly the same four vertices and constrains the first family in return. Incoming heads on both sides are precisely the vertices in this support having a leg at $T$. Every residual neighbor of an incoming head is in the support. A dirty neighbor is also incoming. Three or more incoming vertices would force a four-cycle by the degree lower bound and triangle-freeness. Two opposite incoming vertices would then be independent with only two neighbors, contradicting strict expansion. The two disjoint edges force at least two incoming vertices, leaving exactly two.

Name them $b,k$. Each matching must pair them with the two nonincoming heads $h,j$. The two matchings differ by cross-intersection. An edge of the opposite matching cannot occur, since its nonincoming endpoint makes it clean and it would miss the other opposite edge. The only remaining way to give the middle vertices degree two is the edge $bk$. This gives $h-b-k-j$ and $j-b-k-h$ with middle degrees exactly two. The argument permits extra neighbors of the endpoints.

For the packing assertions the labels $RS,YU$ avoid $T$ and are distinct. If $bT$ is free, the six displayed triangles of Theorem 4 use only the released edges, free legs, ordinary labels and spokes. A packed $kT$ can be released by moving $klT$ to $xkl$, since $l$ avoids $a,c$ by packed-leg uniqueness, $b$ by freeness and $h$ by absence of $hT$. This exchange and its symmetric version force both incoming legs to be packed.

For distinct owners $biT,klT$, an internal contact $iTP$ with partner $irP$ forces $rT$ absent by the one-leg hypothesis at $irP$. The clean partner of $b$ can be chosen from $h,j$ to avoid $r$. The eight-for-nine exchange uses distinct spokes on $ah,cb,kl,ir$ in this orientation. The third ordinary label contains $T$ and is distinct from the other two, even when $P$ coincides with a witness tip. This contradicts the rank with spokes. Symmetry excludes internal activity at $lT$ as well.

## 6. Reproduction and extra cases

Use Python 3.13.5 with assertions enabled. Keep the sibling [independent rank routine](../audit.py), [matching and transversal helpers](../joint-review/enumerate_orders.py) and the original constructor's shared rank routine. No third-party Python modules are needed. Run here and expect matching digests and empty differences.

~~~sh
shasum -a 256 -c inputs.sha256
python3 -B ../../core.py | diff -u ../../core.txt -
python3 -B check.py | diff -u check.txt -
python3 -B shape.py | diff -u shape.txt -
~~~

The [supplied output](../../core.txt) reproduced exactly. The [independent reconstruction](check.py) imports no proposed constructor. It rebuilds the graph from edges, checks all three packing ranks and reconstructs both covers and the simultaneous comparison. It explores every legal crown choice, merging equal remaining graphs and purchase sets. It also explores all orders of restoring one missed base at a time. The [output](check.txt) gives the rank, number of crown outcomes, $d,m_0,k$, shape, number of restorations, restoration orders, $\delta$, the four summands of $s$, cover sizes in base then spoke order, $r$ and $\nu(J)$.

All nine supplied cases agree. The rank-19 case has $\delta=s=2$, with only the unused packing capacity contributing to $s$. At rank 21 all 120 restoration orders for the five marked vertices give $\delta=3$ and $s=2$. Choosing $asT$ in advance gives $\delta=0$ and $s=2$. The separate and paired examples give the claimed opposite paths. The rank-17 boundary has four possible crown payment sets and both covers always cost 32.

Additional cases check features absent from those examples.

* Rank 22 realizes the common singleton. Both residual sources are restored and $\delta=0$.
* Rank 21 leaves a head triangle $abc$ in $J$. The comparison has size 17 before adding it. Both the minimum head cover and the additional packing have size one.
* At rank three the exposed native $abA$ participates on both legs in ordinary contacts. Only $aAB$ is internal. The external $bAC$ is charged explicitly. Both covers cost six.
* Another rank-three case uses a free incoming leg. A rank-four case uses a two-step cycle in which both source bases come from displaced owners.
* Paying two unnecessary ordinary labels in the rank-19 case makes the third summand of $s$ equal to $-4$. The total becomes $-2$ and the inequality remains valid with this signed value.

The [local shape check](shape.py) separately enumerates every triangle-free graph pair on the shared four-vertex support and every possible dirty matching among incoming vertices. It imposes expansion only on independent subsets of incoming vertices, since outside neighbors of endpoints are unknown. The [96 surviving labeled patterns](shape.txt) all have the required two paths, 48 with a dirty middle edge and 48 without. This finite check starts after the four-vertex reduction. The script also verifies the free-leg exchanges by edges and checks twenty identifications in the internal-opposite exchange, including coincidences of the extra tip with each witness tip.

The remaining issue is to achieve a sufficient bound on $\delta$ relative to $s$ or to obtain an additional saving. These calculations do not supply such a general choice.

**Integration note.** The coordinator adapted the paths for the research branch, standardized Markdown and regenerated the input digests for these files. The source question is linked at its original repository. The shared-label result now explicitly imposes the qualification from its review.
