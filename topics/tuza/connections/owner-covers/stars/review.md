# Independent review of the simultaneous omissions

25 December 2026. Agent-assisted mathematical review. **Pass** for the [star criterion](omitted-stars.md) and the [five-position theorem](five.md), both partial results for [Tuza’s conjecture](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification. This review tests the arguments and their stated hypotheses. It makes no priority claim.

## Scope and inputs

I checked the [setup](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/README.md), the unit and tip facts it cites, the [first exchange for pairs](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange), [triple localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md) and the [reciprocal exclusion](https://github.com/ProgramComputer/open-math-research/blob/6025374772a5a47d33cd51e67d9f8f81fe3e6b3b/topics/tuza/connections/owner-covers/two-cycle.md) against their uses here. All use the same maximum packing of a finite simple graph. No minimal-counterexample assumption enters.

For clarity, $r$ counts the chosen type 3 owners here, $m$ counts all other exceptional owners and $k$ is the packing size. In the five-position theorem the bound is $2k+m$. To deduce Tuza’s inequality directly from that bound, all exceptional owners must be chosen and the hypotheses must hold for that choice. The criterion in the other note allows repeated spokes but needs its own numerical inequality. Neither note guarantees the requisite choices in every graph.

## Checking the omissions

Every triangle meeting an owner in two edges is that owner. Triangles avoiding exceptional edges lie in units. After paying the $m$ other owners, the remaining triangles are chosen owners, pages, pair demands and three-owner demands. An anchor and its opposite spoke meet the owner and all its pages. The units cover their internal triangles at the stated costs.

* For a pair or a first-case triple, the indicated positions are distinct and have a common label. At most one of the two can be omitted. In the second case the two unused edges in the five-clique are adjacent. A perfect matching of the unused cycle contains one of them, so one indicated position is protected.
* For a third-case triple, the central owner's two positions outside the demand are precisely its auxiliaries. Suppose its central position is omitted on a star edge. The anchor is one auxiliary. If the other auxiliary $q$ is omitted, the indicated position with its label is bought. If $q$ is retained, the central position must be a leaf and $q$ the center of a two-leaf star. Only the other center incidence $p$ can have been omitted at that label. For the demand to be missed, $p$ would have to be its corresponding indicated position, giving $p\to q$. The center rule excludes this. The reciprocal exclusion concerns these two particular positions, so directed cycles elsewhere cause no problem.
* In the five-position argument, a matched owner's singleton omission has a protected or deleted **opposite** endpoint. If that omission is central, this opposite endpoint is the other auxiliary and no designation with its label was omitted. An unmatched owner used for a singleton omits its undesignated position and one auxiliary together whenever it is central. The preceding argument for an omitted auxiliary applies.

Only the five-position argument gives every undesignated nonanchor position a private symbol even if the position has a label in the graph. That convention is safe. The position cannot be indicated or auxiliary in any of the fixed witnesses. A central occurrence is covered by the preceding checks. In the loss calculation a label occurrence counts a designation on one of the remaining $n$ owners.

## Savings and shared resources

In the star criterion, the extra spoke set lies in the residual graph and excludes all unit purchases. All purchased owner positions lie outside the residual graph. The owners are edge-disjoint, and each covered vertex of the star family omits a different position. The exact cost is therefore $2(k-r-m)-d+|B|+3(r+m)-s(J)$.

For the five-position theorem, distinct designated spokes bound the degree at a four-clique by three. Each matched unit pays for the anchor's opposite spoke and that spoke's opposite label. Grouping these payments by actual edge saves at least one for every matched occurrence except one per represented unprotected label in that color. No omission of an owner edge spends these savings. Every unmatched owner used for a singleton gives up two owner payments and adds at most one spoke payment. Its two eligible labels compete for the same resource. Each singleton created by deleting one end of a matched edge uses its own owner and has no competing user.

I checked the deficiency argument in Lemma 1. An exposed vertex next to a singleton can form an edge, one next to a one-leaf star can extend it, and one next to a leaf of a two-leaf star can replace the star by two edges. Each change covers one more vertex. An unused eligible resource also improves the selection. In a shortest path of exchanges, reuse of a center or resource would permit a shortcut to the later target. Thus each exchange can act on its original component. All reachable vertices can be exposed with the original centers and occupied resources unchanged. In a maximum selection their neighbors must be centers, while the reachable vertices themselves are never centers. This proves independence. The two original leaves per neighboring center and the one user per incident resource are all distinct and account for every reachable vertex except the original exposed vertices.

For the polynomial calculation, take $N(S)$ to be the union of all neighborhoods of members of $S$, including any internal neighbors. Removing $S\cap N(S)$ loses at least as many neighbors as vertices and cannot enlarge the resource set. The unrestricted maximum is thus the same as the independent-set maximum, so the stated bipartite Hall calculation applies.

## Loss estimate

A maximizing independent set can discard vertices with exclusive resources. Each remaining real vertex in the set has all its counted nonanchor edges intact. Parallel edges transfer weight separately. Private leaves have weight one and contribute at most zero on either side. Charging half a unit at every eligible vertex in the set uses at most one unit per unmatched owner. For a deleted label the uncapped neighbor contribution is at least one, justifying the cap at one.

For Lemma 2, a designation at a two-designation owner contributes once to each of the counts $f$ and $e$ over the three colors. Thus the extra $f/2$ in the upper bound by $g$ cancels after summation. For sizes one through five the only positive arguments of $g$ in range are $0,1,5$. Three represented colors give no loss, two give at most one and one gives at most two. The loss allowance follows. The total of the $e$ counts over unprotected labels is at most $2b$. The combined savings across the three covers are at least $3n$. The resulting average cost is at most

$$
2(k-r-m)+3m+2(r-n)+3n-n=2k+m.
$$

The excess test must sum over the unprotected labels in the calculation. Total excess below three still guarantees one integral cover of the required size. The size-six example only rules out an unconditional extension of the local estimate.

## Reproduction

Use Python 3.10 or later with assertions enabled. I ran these commands with Python 3.13.5 from this directory.

```sh
python3 -B audit.py
python3 -B rows.py | diff - rows.log
```

The [independent check](audit.py) ended with `PASS 791452`. The second command produced no differences. The [row calculation](rows.py) gave no positive excess through size five and 81 positive rows among 3,003 at size six.

The independent check enumerates every labeled simple graph on at most five vertices. Through four vertices it allows up to four resources, and at five vertices up to two. It enumerates all multisets of nonempty eligibility sets, allowing repeated sets, conflicting singletons and resources with more than two users. Empty eligibility sets have no effect. Parallel edges do not change star coverage or neighborhoods in Lemma 1.

For each resource list the code builds all feasible singleton sets one resource at a time. On the remaining vertices it maximizes coverage by disjoint pairs spanning an edge and triples spanning at least two edges. This directly computed optimum agreed with both deficiency formulas in every instance. The finite check supplements the general proof.

## Integration notes

The revision specifies that the count applies to designations at the retained owners, explains why an undesignated position has a private symbol and identifies exactly when $m=0$. It uses $j$ for the local three-designation count, defines neighborhoods on arbitrary subsets and spells out the Hall reduction. These changes address the reviewer’s requests for precision.
