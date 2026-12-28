# Scope of the weight criterion

Agent-assisted addendum to [Choosing additional switches by weights on bases](potential.md), 28 December 2026 UTC. No Lean or Rocq verification. The target is a restricted form of the [stronger transfer in AI Math Experiments, TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md).

## Weaker assumptions

Keep the notation of the [terminal argument](terminal.md). Let $F$ be finite and simple, let $M$ be a matching with endpoints outside $U$, and assume

$$
\nu(F-M)=\nu(F)=q.
$$

Suppose every edge of $F[U]$ belongs to every maximum triangle packing in $F-M$. Fix one such packing in which every triangle has exactly two heads. As before $A$ consists of heads of ordinary contacts, which are the one-head triangles in $F-M$. Require $A$ independent in $F[U]$.

**Proposition.** Under these assumptions the conclusion $\tau(F+xU)\le 2q$ of Proposition 1 in the [weight note](potential.md) holds whenever its set $S$ exists and satisfies the stated acyclicity condition. In particular Theorem 2 there holds whenever its linear conditions are feasible. No restriction on $\nu((F-M)+xU)$ or on triangles in $F[U]$ is necessary.

*Proof.* Every head edge is a packed base by compulsory use, and the packing has maximum size even in $F$. A wholly exterior triangle or a contact with no packed leg could be appended to it. If an ordinary contact had only one packed leg, replace its owner by that contact. This would give a maximum packing of $F-M$ missing the owner's compulsory base. Thus both legs of each ordinary contact are packed.

For every switched base $ab\in S$ with $a\in A$, the leg $aT$ on each alternate $abT$ is packed by the requirement that $S$ avoid forbidden bases. This is precisely the packed-leg property needed to define terminals. Required bases must lie in $S$. In particular they cannot be forbidden, without any appeal to a packing through $x$.

All contact incidences and matching replacements of Proposition 1 now apply. The active heads are independent, so the other leg of a retained owner at a terminal has a head outside $A$. An alternate replacement also uses a second head outside $A$. This keeps the replacement paths disjoint from ordinary contacts and other terminal legs as in that proof. The matching lift takes place entirely in $F$.

The cover argument for contacts and triangles with two heads is unchanged. For a triangle on three heads, at most one head is in $A$. The edge between the other two heads is a base and cannot lie in $S$. It is therefore purchased. This also covers the additional triangle type.

Finally the sign constraints in Theorem 2 make the positive bases an admissible set $S$, and the weight comparison again excludes directed cycles. This proves the proposition. $\square$

Under these weaker assumptions it is necessary to check first for a base that is both required and forbidden. Its two sign conditions are inconsistent. If no such base exists, the Farkas criterion of §3 in the weight note applies unchanged. Additional statements deduced using rank in $(F-M)+xU$, such as the repeated-auxiliary restriction on a path to a free leg, still require their own hypotheses.

## Rechecking the separating family

The [structural checker](potential-check.py) requires Python 3.10 or later with assertions enabled. Run it from this directory. The comparison should print no differences.

```sh
python3 -B potential-check.py | diff -u potential-check.txt -
```

The checker reconstructs every edge and triangle for $r=1,2,13$ in §4 of the weight note. It checks the owner family, the required and forbidden labels, the matching-weight inequalities, the ordering obstructions, the local configurations used to prove the packing numbers and both covers. The rank upper bounds and the general result are written arguments. The checker does not solve a maximum packing problem at these sizes.

At $r=13$ the [output](potential-check.txt) gives $q=444$ and $1,545$ triangles in the final graph. The minimum cost with every base retained is $889$, exceeding $2q=888$. An explicit switched cover uses $661$ edges. No optimality assertion is made for that switched cover.
