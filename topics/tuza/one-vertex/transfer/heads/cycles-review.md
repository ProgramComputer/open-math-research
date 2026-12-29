# Independent check of the directed-cycle proof

29 December 2026 UTC. Agent-assisted mathematical review of [the proposed theorem](cycles.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I contributed the earlier general observation about omitting exceptional legs. This review checks the subsequent partner-set lemma and its use in both covers. It is not a blind review. No Lean or Rocq verification.

**Verdict.** The theorem passes under the stated hypotheses. A family of edge-disjoint cyclically directed missed triangles must meet every missed triangle in an edge. Other missed triangles can have either orientation. The proof does not require that the heads or ordinary witnesses of different selected cycles be disjoint.

## Partner sets

Each selected base dropped. It has an exposed owner with one active leg, and the support procedure gives at least one internal ordinary contact on this leg. Every such contact has a packed partner at an exposed tip. By base uniqueness its other head is different from the outgoing neighbor on the cycle. If it were the predecessor, the incoming cycle owner would be active at both ends. Thus every partner lies outside the cycle.

For successive heads $i,j$ on a cycle, their outgoing owners have distinct tips $R,S$ since both use head $j$. Any equality of the witness labels would force that label to be $RS$. Then $jRS$ is ordinary and the owner of $ij$ is active on both legs. This argument covers every pair on the three-cycle, including the last and first. Hence **arbitrary** choices of one internal contact per head have distinct labels, regardless of which contacts were assigned in the designation procedure.

If the three partners were distinct outside heads, their bases would have disjoint endpoints and the three new spokes would coexist. The six removed owners are distinct. Each new ordinary contact uses a separate label outside $M$ and two released legs. The three spoke triangles and the cycle triangle use the six released bases once each. Thus the seven triangles would contradict the rank in $(F-M)+xU$.

Each partner set is nonempty, so Hall's condition can fail only on a pair or the full triple. Failure on a pair gives two equal singletons. Otherwise the full union has size at most two. For a union of size two, a singleton repeated twice gives equality, and three sets of size two are all equal. In all other cases one of the singletons is followed by a set of size two in cyclic order. This proves the directed inclusion.

For a chosen side $i\to j$, any head in $P_i$ is also in $P_j$. It gives two arrows toward that outside head witnessed by distinct labels, so $ij$ is exceptional. Now suppose two choices $ij,ik$ produce conflicting omitted legs. The common ordinary contact places $k$ in the first set at $i$ and $j$ in the second. Applying the two inclusions forces the unique owner of $jk$ to have an active leg at each endpoint. This is a contradiction because the two sets use internal contacts, so that owner is exposed. This final exposure check is necessary.

## Costs and coverage

I used [the estimates and row changes](REVIEW.md#1-scope-and-inherited-estimates) to check the accounting. The required sources were reached in the initial alternating search. Left payments off the reached set stay fixed and a new minimum cover on the reduced reached part exactly offsets the matching loss. Retained bases cannot disappear. Reoptimization does not change any earlier designation, support, mark or activity.

The selected triangles use blocked bases that the new comparison matching avoids. They share no edge, so all can be added in $F$, giving $g+m'+t\le D$. The original restoration charge is $3t$. The new spoke cover removes $t$ distinct payments. A removed leg belongs to a blocked owner with its base restored. Since that exceptional tip sees exactly the two base heads, no other base can have an alternate there. Its matching label is paid. Every internal ordinary contact on the leg has either an unblocked partner whose active leg stays paid or a blocked partner in the same live row. The latter partner is supported by that row edge, and cannot be another omitted leg. Contacts involving an unexposed tip were settled separately. The two-cover sum therefore drops to at most $4q-g$.

## Reproduction

The original cycle proof does not specify a numerical example. I tested its selection rule on the [shared-partner instance](matching.md#6-a-graph-with-two-missed-triangles). The earlier rank checker gave the recorded output. In particular all three required ranks are 14. The directed cycle $abc$ hits the transitive missed triangle $abd$ in $ab$. The respective partner sets at $a,b,c$ are $\lbrace d\rbrace ,\lbrace d\rbrace ,\lbrace e\rbrace$, so the only directed inclusion selects $ab$. Restoring all three cycle bases and omitting $aR$ gives a spoke cover of size 29. The base cover has size 27, and the comparison packing including $abc$ has size 14.

With Python 3.10 or later and assertions enabled, run from this directory

~~~sh
(python3 -B check_heads.py | diff -u check_heads.txt -)
python3 -B cycles_check.py | diff -u cycles_check.txt -
~~~

Both differences should be empty. The [second checker](cycles_check.py) verifies the two covers and the comparison packing directly. It also tests all 3,375 ordered triples of nonempty subsets of four outside heads. Each of the 250 triples without distinct representatives has a directed inclusion. These finite checks illustrate the proof.
