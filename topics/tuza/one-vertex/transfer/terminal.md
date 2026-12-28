# A matching transfer with arbitrary ordinary labels and inactive owners

Research argument, 28 December 2026 UTC. [Independent mathematical review](terminal-review.md). No formal proof. The target is a restricted case of the [AI Math Experiments matching transfer](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md), related to [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). The key step adds separate vertices for certain inactive legs to stop propagation after one step.

## Statement

Let $F$ be a finite simple graph. Let $U$ be a set of its vertices, called heads, and $M$ a matching with both endpoints of each edge outside $U$. Let $x$ be a new vertex adjacent exactly to $U$. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Fix a packing of $q$ edge-disjoint triangles in $F-M$, each with exactly two heads. Write its members as $abR$, with heads $a,b$ and exterior vertex $R$. Each such member, or owner, has a base $ab$ and legs $aR,bR$. Lowercase letters except $x$ denote heads and uppercase letters used as vertices are exterior. A contact is a triangle $aRS$. Its label is $RS$. A contact is ordinary if its label is outside $M$. A leg is active if an ordinary contact uses it. A head is active if some incident leg is active. An owner with no active leg is inactive.

Assume that the head graph is triangle-free and that its active heads form an independent set $A$. In particular an active owner has just one active leg. For each exterior vertex $T$, construct the following directed graph.

* Its vertices are the heads $a\in A$ for which $aT$ belongs to an inactive owner $acT$.
* Draw $a\to d$ when $abR$ is an active owner with active leg $aR$, $abT$ is an alternate on its base with $aT$ inactive, and $dbT$ is an inactive owner with $d\in A$.

The one-step argument below ensures that the initial vertex exists whenever the terminal vertex does and $aT$ is inactive. Loops cannot occur, since the base $ab$ already belongs to $abR$.

**Theorem.** If each of these directed graphs is acyclic, then $\tau(F+xU)\le 2q$. It suffices to prohibit directed cycles reachable from a vertex $a$ whose mate $cT$ occurs in a contact of $M$.

No bound on labels at any leg or owner is required. In particular, if every ordinary contact uses one common head, the independence and acyclicity conditions are automatic. The result allows arbitrary inactive owners and unpacked legs. Four-cycles of heads are permitted. For example, if at each $T$ there is at most one head in $A$ with a leg in an inactive owner, acyclicity is automatic irrespective of the cycles elsewhere. The assertion uses the original packing size, even if $\nu(F+xU)>q$.

## One-step observation

All head edges are packed, since otherwise we could append a triangle through $x$ in $K=(F-M)+xU$. There are no wholly exterior triangles and every contact uses a packed leg, since the packing is maximum in $F$. Every ordinary contact has both legs packed. Otherwise replace its sole owner by this contact and the triangle through $x$ on that owner's base in $K$.

Let $abR$ have active leg $aR$, and suppose that an alternate $abT$ has inactive $aT$. Choose an ordinary contact $aRS$ with partner $acS$. Then $T\ne S$. If $aT$ were free, replace $abR,acS$ by $abT,aRS,xac$ in $K$. If $bT$ is packed in $beT$, also replace $beT$ by $xbe$. The head $e$ is different from $a$ by base uniqueness and from $c$ by absence of head triangles. Thus all edges are available, and the replacements give a gain. Consequently $aT$ belongs to some $adT$. As $a\in A$ and $d\notin A$, this owner is inactive.

Call each such leg $aT$ a terminal. Its mate $dT$ is the other leg of its inactive owner. There is at most one terminal per owner. Different terminals at $T$ have distinct mates there.

## Incidences

The right vertices of a bipartite graph are all exterior contact labels and the bases of active owners. On the left use one vertex per active head, one per terminal and some fresh vertices. Retain the supplying triangle on each incidence.

1. For a contact with an active leg and **no terminal**, join its head to its label.
2. For any remaining contact, join a terminal on it to its label if possible, choosing just one such terminal. Otherwise use a fresh left vertex of degree one. These contacts have labels in $M$. In particular, on a contact with an active leg and a terminal, always use the terminal.
3. For each alternate $abT$ of an active owner $abR$ with active leg $aR$ and inactive leg $aT$, join the terminal $aT$ to the base $ab$.

Only an alternate in rule 3 could require an additional purchase when the active leg replaces its base. An alternate with $aT$ active will be paid automatically whenever this replacement occurs.

## Lifting a matching to the old graph

**Lemma.** A matching of size $m$ in the incidence graph gives $m$ pairwise edge-disjoint triangles of $F$.

Keep the contacts selected by rule 1 and the fresh vertices in rule 2. Those in rule 1 have distinct heads and distinct labels. Those from fresh vertices have no active or terminal leg. They cannot conflict with ordinary contacts because both ordinary legs are active. Any two kept contacts on $M$ are disjoint, since their labels belong to a matching and differ. Thus all kept contacts are edge-disjoint.

For each rule 2 incidence selected at a terminal, use the native inactive owner of that terminal in place of the contact. Also tentatively use the native inactive owner of each terminal matched by rule 3. Their bases are distinct. These replacements use no active legs. The only possible interference with a kept contact is at the **mate** of a used terminal and on a label in $M$. No kept contact uses a terminal. At any fixed exterior vertex $T$, at most one kept contact on $M$ is present. If a native owner at $T$ is used because of a rule 2 incidence, the corresponding selected label of $M$ already uses $T$. Hence no kept contact on $M$ uses $T$, and these particular native replacements never interfere.

Suppose a kept contact uses the mate $cT$ of the terminal $aT$ matched in rule 3. Replace its tentative native choice $acT$ by the selected alternate $abT$. Its leg $aT$ is free for this use. The new leg $bT$ differs from $cT$ by base uniqueness. As $b\notin A$, this leg is neither active nor a terminal. If it is the mate of another selected terminal $dT$, this is precisely an arc $a\to d$. Continue at $d$. The sequence cannot repeat a terminal by the acyclicity hypothesis and ends at a leg that is not a mate of any selected terminal. Indeed no selected rule 2 incidence at this $T$ is possible. Along the path all altered choices use distinct terminal legs, and their other legs are the next mates followed by a leg outside the selected mates. None uses the initially forbidden mate. At each $T$ there is at most one such path. Distinct $T$ give disjoint leg sets.

The bases of all selected alternates are distinct by the incidence matching. They belong to active owners and cannot coincide with a native replacement base. No kept contact uses a base. This proves simultaneous disjointness, including the case of a contact on $M$ with one terminal leg and one active leg. That selected contact is replaced by a native owner at its terminal, even if some other kept ordinary contact uses its active leg.

## Completing the cover

By the lemma every incidence matching has size at most $q$. By König's theorem take a vertex cover of size at most $q$, replacing a fresh vertex by its sole neighbor whenever needed. For selected heads $a$ buy $xa$, for selected terminals buy those legs, and for selected right vertices buy the represented edges. Make one more purchase per owner. For an active owner use its active leg if the corresponding head was selected. In all other cases buy the base.

Every contact is covered by its incidence. Every omitted base has an active leg whose head was selected. This pays its triangle through $x$ and all alternates with an active leg on that head. The other alternates are covered by rule 3. Head triangles and wholly exterior triangles are absent. This proves the stated bound.

## The proposed incidence bound can fail on a directed cycle

Use the nine owners

$$
adT,\quad beT,\quad cfT,\qquad
aeR,\quad bfY,\quad cdZ,\qquad
agS,\quad bhL,\quad ciN.
$$

Add the exterior labels $RS, YL, ZN$ and $M=\lbrace TW,SP,LQ,NK\rbrace$. Add the free legs $bW,dW,gP,hQ,iK$. These are all edges of $F$ apart from those in the owners. Take the nine lowercase vertices as heads. The head graph is triangle-free. The only ordinary contacts are $aRS,bYL,cZN$, so $A=\lbrace a,b,c\rbrace$ is independent. The only alternates are $aeT,bfT,cdT$, producing the directed cycle $a\to b\to c\to a$ at $T$. The other contacts are $bTW,dTW,gSP,hLQ,iNK$.

To see that $\nu(F)=9$, pair $agS$ with $gSP$ and $aeR$ with $aRS$, and do the same in the two other rows. These six pairs each supply at most one triangle. At $T$, the six triangles on bases each use two of the six legs there. The two contacts at $T$ share the same label, so during a packing at most one triangle at $T$ can use just one of the six legs. Thus at most three triangles can be packed there. This also proves the bound for $F-M$, and the owners attain both bounds.

In $K$, packing $aRS$ requires omitting at least one base from $ag,ae,ad$. Otherwise $xag$ is forced, then $aeT$, leaving neither $xad$ nor $adT$ possible. Likewise $bYL$ forces the omission of a base among $bh,bf,be$ and $cZN$ among $ci,cd,cf$. These triples of bases are disjoint. All triangles other than these contacts use a base, so $\nu(K)=9$ as well.

Take the three ordinary-contact incidences, the three alternate incidences and the four fresh incidences from $dTW,gSP,hLQ,iNK$. They form a matching of size ten, exceeding $\nu(F)$. Thus the matching lemma itself needs a restriction or a change. There is no failure of the transfer here. Buying all nine bases and the seven exterior labels suffices.

An independent check of the numbers in this example can use Python 3.10 or later with assertions enabled. The [script](cycle.py) constructs the original graph, reconstructs every triangle, computes packing numbers by branching on triangles and checks the ten incidences and sixteen purchases. This command should print no differences.

```sh
python3 -B cycle.py | diff -u cycle.txt -
```
