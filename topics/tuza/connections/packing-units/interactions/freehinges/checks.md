# Checks of the non-leg proof

The [argument](argument.md) is a written proof. The supplementary
[Python checker](verify_exchanges.py) tests edge use in 23 local exchanges.
A [second checker](verify_payments.py) tests local cover decisions.
Both are development checks. A [separate reviewer](review/review.md) checked
the theorem, case coverage and budget and wrote two independent tests. No Lean or
Rocq proof is claimed.

## Reproduction

Use Python 3.10 or later with assertions enabled. The reference run used
Python 3.13.5. No external packages are needed. In this directory run

```sh
python3 -B verify_exchanges.py
python3 -B verify_payments.py
```

Compare the first run with the [exchange output](verify_exchanges.log),
which ends in `PASS 7560`. The last number counts oriented alignments of pairs of
inserted edges, including alignments already precluded by the owner words.

Compare the second run with the [payment output](verify_payments.log).
It checks both exceptional contacts that use a spare slot at an odd
cycle, all 423 combinations of an eligible payment on $Q$ with nonempty
payments on $ut,wb$, and the 27 local possibilities in a group cycle.
A payment is recorded by two bits indicating which covers buy the leg.
The checks include the extra condition used when a contact itself plays
the role of $Q$ elsewhere. The counts concern the local decisions, not
the number of whole graphs or cycle lengths.

## Exchange method

Each distinct listed word `abcd` represents one distinct owner $a:bc[d]$.
This specifies the packed edges $ab,ac,bc$, legs $ab,ac$, red edges $bd,cd$
and hinge $ad$. The code first checks that each proposed insertion uses
only specified red edges and packed edges of removed owners, and that the
number of insertions is one greater than the number of removed owners.

Different letters can name the same vertex except where the stated
conditions exclude this. To rule out an edge collision, take two occurrences
of edges among the insertions and try each of the two possible alignments of
their endpoints. Start with all names separate and impose just those
identifications. The code rejects a proposed alignment if it collapses
distinct vertices specified in a word or inequality, reuses an edge of the
packing, forces a red edge to be packed, turns a hinge into a red edge or
leg, makes a red triangle, or forces a page on a leg.

Each rejection persists if more vertices are identified. For example, a
forced page on a leg either survives or one of its edges becomes a loop,
which also contradicts the input conditions. It therefore suffices to test
the least identification for each alignment. Every coincidence would have
to realize one of those alignments. A collision inside a single inserted
triangle is tested in the same way. A loop on any inserted edge is already
excluded by its prescribed use as a packed or red edge.

## Cases and scope

* The first ten checks cover the two initial exchanges. The digits name
  the two connector colors, with 1 for blue. The cases ending in `one`
  use a single owner for two blue connectors.
* The next two checks cover the opposite-end exchange with $r\ne t$.
  In the red case the tip of the owner of $vw$ is assumed different from
  $h$.
* The final eleven checks are for the directed-cycle argument. The
  first four use $p\ne z$ with a red connector, the existing owner at
  $p=t$, a separate connector owner with tip different from $x$, or
  a separate connector owner with tip $x$ and $c\notin\lbrace b,r\rbrace$. The
  next three repeat the blue cases for $p=z$ and a blue mark at $vw$,
  with $y$ the new partner apex. The last four check the two possible
  second exchanges at $c=b,r$ under each branch. The owner `wksn` of
  $wk$ is shown with its forced tip $n$, the apex of the red partner
  `nrdx`. The $c=r$ checks use $e\ne v$ and $j\ne v$ for $J=k:le[j]$.
  The proof justifies these inequalities by the forbidden directed
  three-cycle and the uniqueness of marks.

The program assumes the listed owners are distinct, with the $F=A$
exception handled separately. It checks that the displayed insertions
give augmentations under the encoded hypotheses. The written proof
justifies those hypotheses, proves that the cases exhaust the relevant
possibilities and accounts for both covers.

## Revision during development

An initial draft incorrectly treated $ph$ as a red edge. It is the
hinge of $p:aq[h]$. Thus it excludes $p=b,r$ but need not exclude $p=z$.
At $p=z$ the proposed first exchange would have reused $vz$. The current
argument handles this case separately. A second blue mark at $vw$ gives
a different exchange. If $vw$ has no mark, the lone blue mark at $va$ can be paid
by $va$ in cover zero and its connector $vz$ in cover one, with a
separate budget check when the owner is second in a group. A red mark
at $vw$ already supplies a connector payment. The exchange checker treats $F=A$ separately in both branches.
