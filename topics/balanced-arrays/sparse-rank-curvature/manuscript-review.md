# Independent manuscript review, 22 December 2026

Agent-assisted reading of the revised “An effective sparse-rank bound for balanced binary arrays,” independent of prior reports and formal proofs.

**Verdict.** Theorem 1 is sound as stated. The coefficient bound is unconditional within the stated range. The argument for the zero count applies when the additional strict factor-four test passes. The general question in [Alexandersson’s issue 2005](https://github.com/PerAlexandersson/RealRooted/issues/2005) remains outside it.

I checked the insertion counts and all three uses of [Kahn and Neiman, Lemma 8, p. 9](https://arxiv.org/pdf/1001.0610v1#page=9). Pairing weights depend only on the undirected data. At fixed common cells, each blue-exclusive marked cell contributes the same average factor, which gives the required exponent difference. I also checked the conditional tail argument, the two deficit ranges and their constants, and the alternating signs. The direct Markov argument suffices for the small-deficit case. I ran `python3 -IB verify.py` and recovered the claimed crossover. The rounded infinite family has the stated first-order separation.

**Exposition.** The outline and the separation of sufficient tests from the actual zero count are helpful. For clarity, state that the column pairing weights are multiplied and their averages factor because the pairings are chosen independently. No unresolved mathematical gap found. This review gives no formal certification.

## Editorial follow-up, 22 December 2026

The proof now states how independent column pairings let the weight averages factor. The archived example was reproduced byte for byte.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
