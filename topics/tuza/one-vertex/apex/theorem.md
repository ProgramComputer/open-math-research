# An unused vertex seeing each packed triangle twice

**Partial theorem for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343).** We prove the factor two bound for a maximum packing whose members each have at least two neighbors of a common unused vertex. Local packing exchanges suffice even if some members have three such neighbors and some have two. No Lean or Rocq verification is claimed.

## 1. Statement and idea

For a finite simple graph $G$, write $\nu(G)$ for the largest number of edge-disjoint triangles and $\tau(G)$ for the smallest number of edges meeting every triangle. These are the parameters in [Aparna Lakshmanan, Bujtás and Tuza, §1, p. 382](https://doi.org/10.1007/s00373-011-1048-8).

**Theorem 1.** Let $x$ be a vertex of $G$. Suppose there is a maximum packing $\mathcal T$ of edge-disjoint triangles with the following properties.

- No member contains $x$.
- Each member has at least two vertices in $U=N_G(x)$.

Then $\tau(G)\le 2\nu(G)$.

The triangles inside $U$ give four-cliques with $x$. We can pay for two opposite edges of each such clique. For a packed triangle with only two vertices in $U$, we will pay for the edge between them and reserve one payment. The difficult triangles use two of the remaining packed edges and one connecting edge. Put these demands into a graph on the remaining packed edges. We will prove that after some immediate purchases, its cycles have even length. Then the smaller part of a bipartition gives a cover within the reserved budget.

The proof uses a [finite check](check.py) on six patterns of three demands. The purpose of the check is to control which demands can meet when both remaining edges of one packed triangle are active. All subsequent deductions apply at arbitrary order.

## 2. Reduction to a graph of demands

Call vertices in $U$ heads, and call the vertices outside $U\cup\lbrace x\rbrace$ exterior. Use lowercase letters for heads and capitals for exterior vertices. An internal member $abc$ lies entirely in $U$. An external member $abR$ has base $ab$ and two legs $aR,bR$. These legs are mates. Write $p,q$ for the numbers of internal and external members respectively.

Every edge of $G[U]$ is packed, since otherwise the two spokes from $x$ would complete a new disjoint triangle. For a fixed $R$, the bases of all members with exterior vertex $R$ form a matching. Two sharing a head would reuse its leg to $R$.

**Lemma 2.** Pay every base. For each internal member, pay any one of its edges and the spoke from $x$ to the opposite head. Every remaining uncovered triangle has one of the following forms.

- An exterior contact, denoted E, is a triangle $aRS$ with both legs $aR,aS$ packed.
- An interior contact, denoted P, is a triangle $adR$ with both legs $aR,dR$ packed and $ad$ in an internal member.

*Proof.* These payments cover every triangle at $x$. Indeed the chosen edge and opposite spoke meet all faces of the corresponding four-clique. The exterior graph contains no triangle, since no edge in it is packed.

A triangle in $U$ avoiding all bases and distinct from every internal member would use one edge from each of three distinct internal members, say $abf,bcg,cah$ for the triangle $abc$. Their extra heads $f,g,h$ are pairwise distinct, as equal heads would give a shared edge. They all lie outside $abc$. Replace those three members by $abc,xaf,xbg,xch$ for a gain of one.

In $aRS$ at least one leg is packed by maximality. If only $aR$ is packed, replace its member $abR$ by $aRS$ and $xab$.

In $adR$ avoiding all bases let $adf$ be the internal member. If neither leg is packed, replace $adf$ by $adR$ and $xaf$. If only $aR$ is packed in $abR$, the head $b$ is distinct from $d,f$ because $ad,af$ are already packed. Replace $abR,adf$ by $adR,xab,xdf$. Each replacement increases the packing. This proves the lemma.

Use the graph on the $2q$ legs with a contact edge joining its two legs. We call the graph with **all** E and P contacts the full graph, including P contacts already paid at their internal edge. From the full graph delete the paid P contacts. At most $q$ further payments suffice if the resulting graph has a vertex cover of size at most $q$.

Repeatedly remove any pair of mates of which at least one is isolated in the current graph. Pay for the other leg, or pay nothing if both are isolated. This spends at most one per removed pair. Call the graph left over $K$. Every remaining leg and its mate have positive degree in $K$. We use this fact even when a particular contact in an exchange is in the full graph only.

## 3. What three contacts force

Fix a member $abR$. Consider two distinct full contacts at $aR$ and one full contact at its mate $bR$. The following alternatives express the restrictions imposed by maximal packing size. The order of the first two contacts is immaterial.

**Lemma 3.**

1. Suppose the first two contacts are E, via members $acS,adT$ respectively. Then the contact at $bR$ is P and uses the internal member $bcd$.
2. Suppose the first two contacts are E via $aS$ and P via $dR$. Write $dcR$ for the member containing $dR$ and $adf$ for the internal member. Then the following rules hold.
   - For an E contact at $bR$, the exterior neighbor must be $S$. Either $bdS$ is a member, or both $acS,bfS$ are members.
   - For a P contact at $bR$, the other leg must be $cR$, and $acS,bcf$ are members.
3. Suppose both contacts at $aR$ are P. Their two connecting edges belong to the same internal member.

*Proof by finite enumeration.* Restrict attention to the packed members required by these three contacts, the required edges between exterior vertices, and all spokes from $x$ to the heads in those members. Any collection of one more disjoint triangle than the listed members in this graph replaces them in $\mathcal T$. All its edges outside the listed members are unpacked, since every edge between exterior vertices and every spoke at $x$ is unpacked.

Here is the complete generation rule used in [the checker](check.py). Start with $abR$. The first two contacts belong to $aR$ and the last to $bR$. Denote the leg currently considered by $uR$.

- For E choose $u y S$ as a member with $S\ne R$, and include $RS$. This determines the other leg $uS$ of the contact.
- For P choose members $udf,dcR$. This determines the other leg $dR$ of the contact. The heads $u,d,f,c$ are distinct. An equality involving $c$ and $u$ or $f$ would repeat an edge of $udf$.

Within a type of vertex use every existing name in turn and one fresh name, assigning new names in order of first occurrence. This covers every identification, by renaming in that order. Reject repeated contacts and collisions between edges of different members. Reuse the same member if encountered again. Each profile fixes all identifications among the listed roles before any exchange. Identifying two heads can invalidate an exchange but gives another profile. For any fixed profile, additional ambient edges and vertices cannot obstruct a replacement on the listed edges.

List every triangle on the resulting edge set. To find a packing gaining one, either take the first triangle and remove every triangle sharing an edge with it, or omit that triangle. Iterate both branches until the required number has been taken or fewer candidates than needed remain. Each reported gain is also checked by directly comparing edge sets. If neither branch succeeds the checker tests the stated alternative for the corresponding pattern. The counts below include all generated profiles, with the first two contacts ordered as displayed.

| Contacts | Profiles | Profiles without a local gain |
|---|---:|---:|
| E E E | 7 | 0 |
| E E P | 13 | 2 |
| E P E | 16 | 3 |
| E P P | 42 | 1 |
| P P E | 34 | 2 |
| P P P | 166 | 8 |

All sixteen remaining profiles satisfy the rules, proving Lemma 3.

## 4. The cycles of the remaining graph

**Lemma 4.** If $aR$ and its mate have positive degree in $K$, and $aR$ has contacts of both kinds in the full graph, then $aR$ has exactly one of each kind in the full graph.

*Proof.* Fix the P contact through $dR$ and write $abR,dcR,adf$ as in Lemma 3. If there were two E contacts at $aR$, its mate could have only P contacts by rule 1. Apply rule 2 to each E contact and the fixed P contact. The two corresponding exterior vertices $S,T$ would require two members $acS,acT$ using the same base, which is impossible.

If there are two P contacts, rule 3 gives the same internal member $adf$ for both. Thus $fR$ also occurs in an external member, say $fgR$. The members $dcR$ and $fgR$ differ because $adf$ already uses $df$. The six heads $a,b,d,c,f,g$ are distinct by the matching property at $R$. Fix the E contact through $aS$.

If $bR$ has an E contact, rule 2 applied at the two P contacts forces a member $bdS$ or $bfS$. Interchange $d,f$ and $c,g$ together if needed to take $bdS$. Applying the rule to the P contact through $fR$ now forces $agS$. The first row below gives a gain. If $bR$ has a P contact, rule 2 applied at $dR$ gives $acS,bcf$, so the second row gives a gain.

| Removed members | Replacement |
|---|---|
| $abR,dcR,fgR,adf,agS,bdS$ | $xab,xcd,xfg,RSb,Rag,Rdf,Sad$ |
| $abR,dcR,fgR,adf,acS,bcf$ | $xab,xcd,xfg,RSa,Rbc,Rdf,acf$ |

In each row the only edges needed besides those removed are spokes and $RS$. These contradictions prove the claim.

**Lemma 5.** A cycle of $K$ cannot use two consecutive E contacts.

*Proof.* Suppose a cycle contains $zA,zB,zC$ consecutively, with both intervening contacts E. Their members are $zaA,zbB,zcC$. The heads $z,a,b,c$ are distinct by base disjointness, and $A,B,C$ are distinct since the cycle is simple. Rule 1 forces the internal member $abc$ and forbids every E contact at $bB$.

The other cycle edge at $zA$ cannot be E. Otherwise, writing the member of its next leg as $zdD$, rule 1 would also force the internal member $abd$. The two internal members would share $ab$, so $d=c$ and hence $D=C$ by base disjointness. But $A,B,C$ would then form an exterior triangle.

Thus $zA$ has a P contact as well. Consider a contact at its mate $aA$. If this contact is P, rule 2 at $zA$ forces $bA$ to be packed. Indeed $zbB$ is the member providing the E neighbor at $zA$, so $b$ is the head called $c$ in the P alternative of rule 2. The legs $bA,bB$ then give an E contact at $bB$, a contradiction. Therefore $aA$ has an E contact, necessarily via $aB$ by rule 2. In the same way $cB$ is packed.

Write $adB,ceB$ for the two further members. They differ since $ac$ is already packed in $abc$. The matching at $B$ makes $z,b,a,d,c,e$ pairwise distinct. Remove $zaA,zbB,zcC,adB,ceB,abc$ and use

$$
xad,\quad xbz,\quad xce,\quad ABa,\quad BCz,\quad Bbc,\quad acz.
$$

This gain of one is impossible.

**Proof of Theorem 1.** A cycle of P contacts stays at a fixed exterior vertex. By rule 3 all its connecting edges come from one internal member. It would have to be a triangle, but we deleted the contacts on one paid edge of that member.

In any remaining cycle, E contacts are never consecutive by Lemma 5. Neither can an E contact be followed by two P contacts. Those P contacts would use the same internal member by rule 3, so the first leg after the E contact would have a second full P contact to the third head of that member. This contradicts Lemma 4. Thus the contacts alternate and every cycle is even.

The bipartite graph $K$ has twice as many vertices as remaining pairs. The smaller side of a bipartition covers all its edges at a cost of at most one per remaining pair on average. Including the earlier purchases, we use at most $q+2p+q=2\nu(G)$ edges.

## 5. Reproduction

Use Python 3.10 or later with assertions enabled. No third-party packages are needed. In this directory run

```sh
python3 -B check.py
```

The checker prints the six rows of Lemma 3 and validates the three explicit exchanges in Lemmas 4–5. Its last line should be

```text
PASS. 278 profiles, 16 survivors, 3 further exchanges.
```

The code checks only the local alternatives and the three displayed replacements. The reduction and the proof about cycles are mathematical arguments above.
