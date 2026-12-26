# Independent review of the unused-vertex theorem

26 December 2026. Agent-assisted independent correctness and readability review for issue 343.

**Verdict.** I found no mathematical gap in Theorem 1 or the finite check of Lemma 3. The argument proves $\tau(G)\le 2\nu(G)$ for finite simple graphs admitting the stated maximum packing and vertex $x$. The hypothesis concerns a single common $x$ outside every packed triangle, with at least two neighbors in each member. The conclusion is a partial result for Tuza's conjecture. I did not review novelty, and no Lean or Rocq coverage is claimed.

I reviewed the following SHA-256 snapshots.

| File | SHA-256 |
|---|---|
| `theorem.md` | `d0f959f86b275cf9833513bced24c9a3b538b0ea0845fd8c9389a25c8be1bc59` |
| `check.py` | `78f29f934f76d1dfc72785fe3d9e299c5501e425fb2961e5644313ee64b7d2c3` |

## Reduction and exchanges

I used the edge versions of both parameters. A packing consists of edge-disjoint triangles, and a cover is a set of edges intersecting every triangle. An improving packing may use $x$. This is essential because maximum cardinality is taken over all packings of $G$.

Set $U=N(x)$. All spokes at $x$ and every edge between exterior vertices are unpacked. An unpacked edge inside $U$ would immediately augment the packing with its two spokes. A triangle wholly exterior would also augment it. At any exterior vertex $R$ the packed bases form a matching because a shared head would reuse the leg to $R$.

I checked all four exchanges of Lemma 2.

- A triangle in $U$ avoiding every base and distinct from the internal members uses three distinct members. The three extra heads lie outside the triangle and are distinct, since any two source members already meet in a head. The three new triangles at $x$ have six different spokes. Their opposite edges $af,bg,ch$ come from the removed triangles and avoid $abc$.
- If only $aR$ is packed in $aRS$, the replacement $aRS,xab$ uses the unpacked $aS,RS,xa,xb$ and two different edges of $abR$.
- If neither leg in $adR$ is packed, $adR,xaf$ uses different edges $ad,af$ of $adf$ and otherwise unpacked edges.
- If only $aR$ is packed in $adR$, the member $abR$ cannot have $b=d$ or $b=f$ since $adf$ owns $ad,af$. The spokes of $xab,xdf$ are distinct. The remaining new triangle $adR$ uses only $ad,aR$ and the free $dR$.

Every triangle at $x$ is covered by its paid base or by the selected opposite edges of a four-clique. These cases leave exactly the possible E and P contacts of the proof.

## Independent finite check

I ran `python3 -B check.py` under Python 3.13.5 with assertions enabled. The six rows and the three exchange validations passed. I also reconstructed the profiles by partitioning all head slots and exterior slots independently before testing any packed edge. This includes coincidences of entire members. I merged repeated members and rejected repeated contacts, degenerate triangles, and shared edges of distinct members. In a P contact $udf,dcR$, $c=u$ or $c=f$ would repeat an internal edge. Thus the checker's early distinctness filter discards no admissible profile.

For each resulting profile I independently searched for one extra packed triangle. I branched on a graph edge, either leaving it unused or choosing one incident triangle and removing its three edges. The search uses exactly the member edges, the required exterior edges and all spokes to listed heads. Every other packed triangle is edge-disjoint from that set. I obtained the following counts, with equality of the full labeled profile sets and of the gain decision for every profile when compared with the supplied checker.

| Pattern | Profiles | Local gain | No local gain |
|---|---:|---:|---:|
| EEE | 7 | 7 | 0 |
| EEP | 13 | 11 | 2 |
| EPE | 16 | 13 | 3 |
| EPP | 42 | 41 | 1 |
| PPE | 34 | 32 | 2 |
| PPP | 166 | 158 | 8 |
| Total | 278 | 262 | 16 |

I checked all 16 survivors against the stated rules using the original role assignments. A surviving profile need not extend to a globally maximum packing. Only necessity of the rules is used.

## The remaining graph

Once an isolated leg and its mate are removed, paying the mate covers every contact lost at that step. Every surviving leg has a surviving mate of positive degree. In particular, each use of Lemma 3 at a cycle vertex has its third contact available, including applications that use a paid P contact in the full graph.

For Lemma 4, two E contacts and a fixed P contact at $aR$ force a P contact at $bR$ and then two different owners for $ac$. With two P contacts, rule 3 gives $adf$. The members $dcR$ and $fgR$ cannot coincide because that would reuse $df$ from $adf$. The matching at $R$ now gives six distinct heads. For an E contact at the mate, rule 2 forces $bdS$ after relabeling and then $agS$ since $bfS$ would reuse $bS$. For a P contact it forces $acS,bcf$. In both exchanges $xab,xcd,xfg$ use disjoint spokes and three removed bases. In the first row the other four triangles use the disjoint edge triples $(RS,bR,bS)$, $(aR,gR,ag)$, $(dR,fR,df)$ and $(aS,dS,ad)$. In the second row they use $(RS,aR,aS)$, $(bR,cR,bc)$, $(dR,fR,df)$ and $(ac,cf,af)$. Only $RS$ and spokes lie outside the removed triangles.

For Lemma 5, consecutive E contacts at $zB$ force $abc$ and prohibit E contacts at $bB$. Another E contact at $zA$ would force an internal member sharing $ab$, hence the same third head $c$ and the same exterior $C$. The exterior triangle $ABC$ is impossible. Thus $zA$ has a P contact. A P contact at $aA$ would force $bA$ and give the forbidden E contact at $bB$ using $AB$. Rule 2 therefore forces $aB$, and symmetry forces $cB$. The owners of $aB,cB$ differ because $abc$ owns $ac$. In the displayed replacement, $xad,xbz,xce$ use six distinct spokes and the three bases at $B$. The other four edge triples are $(AB,aA,aB)$, $(BC,zB,zC)$, $(bB,cB,bc)$ and $(ac,az,cz)$. This is another valid gain of one.

On a P-only cycle all contacts stay at a single exterior vertex. Rule 3 propagates one internal member around that cycle, so only a triangle could occur. Its paid edge has been deleted. In an E-P-P run, the two P contacts likewise use one internal member. The first P leg has a second full P contact to the last leg, contradicting Lemma 4 even when this additional contact was paid. Lemma 5 excludes E-E, so every cycle alternates. A smaller side of the bipartition covers the remaining edges using at most half the remaining legs. The removed pairs and surviving pairs together cost at most $q$, in addition to the initial $q+2p$. This proves the claimed bound, including empty cases.

## Readability

Two local clarifications would help. In Lemma 3, specify that all identifications **among the listed roles** have already been fixed before using a replacement. An identification may invalidate a particular exchange, but belongs to its own profile. Additional ambient edges and vertices cannot obstruct the exchange for a fixed profile. In Lemma 4, mention explicitly why $dcR$ and $fgR$ differ before invoking the matching property. Neither clarification changes the proof.

## Reproduction

Run [the second checker](review.py) with `python3 -B review.py` in this directory. The final comparison calls the supplied generator and packing solver.
