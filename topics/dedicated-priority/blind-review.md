# Independent blind review of the priority counterexample

## Written verdict, 29 December 2026

**Pass.** The example disproves the general discounted priority conjecture of Saghafian and Veatch, Section IV, p. 1050. It excludes even a policy required to follow the disputed priority only at the initial state, among the stationary Markov policies used in their model. I found no mathematical gap. The conclusion leaves the separate floater example and the average-cost question open.

This was an agent-assisted review in fresh context. I received the source citation, the conjecture, the anonymized manuscript and its Python check. I had no role in developing the argument and received no earlier review verdict. I reached my mathematical judgment before receiving status updates about the evolving Lean statement and recorded it before opening any Lean sources. The anonymous copies had SHA-256 digests `63e8c6a4e4b8a998dda3ce8c943dd27f5f8346c051baf6395199f48f7c86d06c` (paper.tex) and `60d364a5cda360d8ba9ac9cf5f428206e7c80589476f2538fd1b6d216f511ee9` (verify.py).

## Source and scope

I checked the [published article](https://doi.org/10.1109/TAC.2015.2454771), in particular [Section IV](https://scholar.harvard.edu/files/saghafian/files/saghafian-veatch-ieee2016.pdf#page=5) and the [model and cost on pp. 1046–47](https://scholar.harvard.edu/files/saghafian/files/saghafian-veatch-ieee2016.pdf#page=1). The question asks whether the server with sole access to its own class should prioritize it if its own holding-cost times service-rate index is maximal. This general assertion precedes the floater illustration. The source explicitly permits restriction to stationary Markov policies. The number of jobs includes jobs in service, the admissibility conditions allow idleness, and stabilizability concerns existence of a stable policy. A comparator may idle outside the binary cube. The proposed bounds also allow any feasible continuation there.

I used the source's order of classes and servers, with the shared class first. Service to it has rates $1/10,1,1$. Servers 2 and 3 alone serve their respective exclusive classes at rates $4,6$. The holding costs are $3,1,1$. Thus server 2 has a strict preference $4>3$, and server 3 has $6>3$. The independent arrival rates are all $1/10000$. The diagonal loads are $1/1000,1/40000,1/60000$, satisfying both inequalities in Theorem 1(i). The shared job can go to server 2 while server 3 serves its own job. Server 1 cannot simultaneously work on that same job. Theorems 2–4 require additional hypotheses that fail here. I also checked [Saghafian, Van Oyen and Kolfal, Theorem 3, p. 900](https://saghafian.scholars.harvard.edu/sites/g/files/omnuum11646/files/saghafian/files/pdf_47.pdf#page=9). The noncollaborative W-network result requires shared rates at least as fast as the exclusive rates.

## Independent reconstruction

I ran `python3 verify.py` and wrote a separate [standard-library check](independent.py). Run `python3 independent.py` in its directory. Both scripts passed. I enumerated all subsets of the five available server-class edges and kept matchings on the jobs present. This gives 39 state-action pairs and five priority actions at the full binary state. I used integer rate units of $1/10000$. The sum of the largest rates per server and all arrival rates gives $q=101003/10000$. The discount to a potential event has mean $q/(1+q)$ and the expected discounted holding time up to that event is $1/(1+q)$. Thus a unit of the discrete objective corresponds to $1/(1+q)$ units of continuous cost.

The clearing minimum at the initial state is $68/35$ and its priority excess is $4/185$. I checked both comparison inequalities on the cube. Outside it, one jump cannot reach the only negative lower value at the empty state. For the upper bound, a departure decreases the linear holding cost and may decrease the proposed upper function still further. The entire arrival contribution there is $5/10000<1/200$. The lower comparison function is bounded, so its discounted terminal contribution vanishes uniformly. Monotonicity alone gives the upper comparison from finite iterates starting at zero. The initial step with priority gives the lower bound $1525693/70000$ in stage-cost units. The witness costs at most $302705181/14000000$. The difference is $2433419/14000000$, or $2433419/155404200$ in continuous cost.

As a separate test I stopped at the first arrival, including arrivals that leave the queues binary. I assigned zero continuation cost for the lower calculation. For the upper calculation I charged the cost of idling forever from that moment. At a post-arrival state $y$ this is $g(y)+5/10000$, since the expected added cost rate after a further time $t$ is $5t/10000$. Suppressing all service after that arrival bounds the actual cost along each arrival path. Before the stopping time each departure reduces the job count. I solved these two recursions by job count, minimizing for the lower bound and fixing the witness for the upper bound. One initial potential event with priority and unrestricted lower continuation, even on a self-transition, gives an independent continuous-cost gap greater than $1/50$. This test does not use the comparison functions or truncate the time horizon.

## Readability

The opening explains how the slow shared server changes the value of postponing service. The worked assignments make the noncollaboration constraint explicit. The proof roadmap, table and two numbered lemmas let readers check the entire comparison without reading code. The margins in the bounds are justified by one-jump estimates, and the proof explains why the priority step must be retained. I found no hidden calculation that requires a new lemma. The one clarification I recommend is to define a stationary policy explicitly as a state-to-action map and cite the restriction on p. 1046 at that point. This makes the quantifier in the result immediately comparable to the source.

For readers interested in history-dependent policies in the uniformized model, the lower bound also follows by conditioning at every step. Apply the lower comparison to whichever admissible action is chosen, keep the stronger bound on the first step, and let the bounded discounted terminal term vanish. This extension is optional for the stated theorem.

## Formal theorem comparison after written review

I rebuilt the seven supplied modules in a fresh directory using Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) with the supplied mathlib cache. With the toolchain and dependency search path configured and the current directory on `LEAN_PATH`, the equivalent commands are

```sh
set -e
for m in PriorityModel PriorityClaim Certificate Exterior Scaling Horizons Resolution
do
  lean -DwarningAsError=true -s 64000 "$m.lean" -o "$m.olean"
done
printf '%s\n' 'import Resolution' '#print Dedicated.Claim' '#print axioms Dedicated.resolution' '#check Dedicated.resolution' | lean --stdin
```

All seven compilations passed. The reported type was `Dedicated.resolution : Dedicated.Claim`. The axiom report contained only `propext`, `Classical.choice`, and `Quot.sound`. I inspected the expanded proposition and its definitions. This local rebuild did not independently establish the mathlib revision or replay an export with a second kernel.

- `State` ranges over all triples of natural numbers. `Rule` maps each state to a deterministic complete assignment. The action type enforces server access, and `legal` bounds the assignments to each queue, including the sum over all servers on the shared queue. Assignment code 1 in the first coordinate means that original server 2 serves its own class.
- `weighted` has the three unit arrival terms, the service terms in units of $1/10000$ and the unused service probability weight. The total weight is proved to be $101003$. The denominator $111003$ in `step` therefore gives exactly the source's discounted transition with stage cost $g$. The dedicated loads and both strict index comparisons are checked numerically for these same data.
- `horizon` starts at zero and uses that transition recursively. The theorem checks boundedness and compares suprema over all horizons. The upper witness agrees with the table and idles off the cube. The certificate uses a slightly stronger lower function at the origin, where natural subtraction gives zero in place of $-1/1000$. The cube check verifies this variant directly. The error $24(15/16)^n$ tends to zero and dominates the residual from stopping the lower iteration. The comparison includes every admissible stationary policy assigning the priority action at the initial state.
- The exact formal lower bound on the **difference** is $2433419/14000000$ in stage-cost units. Both endpoints are evaluated at $s=(1,1,1)$. The theorem fully checks the manuscript's discounted stationary comparison in the source's uniformized formulation. It takes that formulation as the model. The passage from continuous-time sample paths and the discounted integral to the uniformized equations, and the sufficient stability theorem used to interpret the loads, are outside the Lean proof. A claim to have formalized these probabilistic reductions or arbitrary history-dependent controls would go beyond the theorem.

## Coordinator response

The manuscript now defines the stationary policy at its first use in the model and cites the source restriction on p. 1046. It describes the zero truncation at the empty state, the bound on the finite-horizon error and the formal scope. See the [publication verification record](verification.md) for the release pin, statement comparison and three kernel checks.
