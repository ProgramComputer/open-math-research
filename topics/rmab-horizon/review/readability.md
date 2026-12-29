# Independent manuscript and attribution review for #824

**29 December 2026 UTC · agent-assisted review.** I had no role in developing this argument. I read the source and inspected all five rendered pages of the corrected manuscript independently of the formal proof. I checked the mathematics against the cited articles and compared the scope in the topic README and literature note. This review does not certify any Lean theorem or the build.

**Judgment.** The proof of the uniform-horizon counterexample and the contradiction to the segmented bound are sound. The proof of convergence to $1/2$ applies to the original model, in which state $D$ pays zero. The correction gives the earlier disproof proper prominence. The following requests concern the draft reviewed before the [changes recorded below](#resolution).

## Changes requested

1. Identify the original reward table in Corollary 6. The immediately preceding paragraph changes the reward at $D$. The upper bound in the corollary counts only live arms. For the variant, reserve the first half of the arms and leave all others passive. From time one onward a passive arm has live probability $z$ evolving by $z\mapsto z/2+\delta(1-z)$. Thus its probability of occupying $D$ tends to $1/(1+2\delta)$. Every unreserved arm earns more than $1/32$ there, so these extra rewards alone contribute at least $1/64$ in the population limit. The distinction affects the conclusion.
2. Cite EDGE-Public, Part III, §2 and Lemma 3.1 (S7), at the start of the proof of Corollary 6. The conditioning and the estimate obtained by marking $b$ fair labels coincide with those steps. The reservation policy parallels §6.1. An acknowledgment of the shared argument suffices without any claim about how it was discovered.
3. Use “upper limit of expected time-averaged reward per arm” in Theorem 1 and the README. Restrict the conditional-expectation convention at the start of §3 to the two one-step lemmas. Equation (3) averages over histories for a given start.
4. Direct the literature note to [v1, §4.1, Conjecture 1, p. 9](https://arxiv.org/pdf/2511.08097v1#page=9). In the README, distinguish [v2, (14), p. 12](https://arxiv.org/pdf/2511.08097v2#page=12) from [Assumption 1, p. 13](https://arxiv.org/pdf/2511.08097v2#page=13).

## Mathematical and source checks

- [Narasimha and Gast, v2](https://arxiv.org/pdf/2511.08097v2#page=14), §§2–4.1, permit the stated finite kernels, independent conditional transitions and a per-step upper budget. No constraint in the model requires distinct rows or rewards across arms. The feasible occupation has unit reward. Keeping only the probability normalizations bounds the relaxation by one, so zero balance and budget multipliers are valid under Definition 1. The paper's distinct-reward modification also preserves this certificate.
- The two-step live probability is at most one half. The common mass at $D$ gives the lower bound on overlap, attained by the two indicated rows. The passive square is positive. The condition concerns a prescribed action sequence. Protecting the live labels by feedback is a different operation.
- For every feasible action, the probability that no arm enters $A$ at the next step is at least $p=2^{-N}$. The estimate $L(Y)\le H(s)+R$ holds pathwise. Multiplying by the indicator for the complementary event bounds the recovery contribution by $R$ without assuming independence. The weight $1/p$ cancels the excess in the drift sum. Taking the time limit first gives at most $1/2+(1+p)/32\le9/16$. The time-dependent policy and arbitrary-history arguments follow by conditioning. The additional label estimate gives $1/2+2^{-N/2}/16$ for the original table, and reserving half the arms gives the matching limit.
- In [v2, Theorem 5, (15)](https://arxiv.org/pdf/2511.08097v2#page=13) and [Theorem 9, (21)](https://arxiv.org/pdf/2511.08097v2#page=18) the rounding term vanishes. The common bracket is 21. The segment length is 160 at tolerance $1/8$. Equation (4) forces both lower bounds strictly above $5/8$, including for the distinct-reward variant. A horizon permitted to grow with the full instance and the feasible-policy comparison (17) remain separate questions.
- The [EDGE-Public manuscript](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md), dated 25 November 2026, has no individual byline. Sections A and B of Part I give the exact overlap and a norm-one potential after shifting each arm's minimum to zero. This choice also satisfies v2's global minimum convention. Theorems 4.1 and 6.2 in Part III give the all-policy bound and limits $1/4$ and $1/8$ along multiples of four. The upper bound applies to the original stationary policies and the lower policy is stationary. Overview §5 explicitly addresses (15). Applying (21) is an additional deduction. With that same dual and tolerance $1/16$ the segment length is $22\cdot16=352$. The gap allowed by (21) tends to $1/16$, below $1/8$.
- [Hong et al., p. 2](https://arxiv.org/pdf/2609.38132v1#page=2) confirms the role of the conjecture for weakly coupled problems. The related-work distinctions in the literature note are accurate. The homogeneous predecessor uses fixed-word products, the two frozen or periodic examples have zero overlap, and the projection-policy comparison assumes uniform mixing under chosen feedback.

## Readability criteria

1. The opening machine example explains the obstacle and why a uniform horizon matters.
2. The roadmap links overlap, the stationary program, delayed loss and the two substitutions.
3. The weight is motivated well. Introduce $H$ by explaining that excess live arms are already certain to be lost when no arm is in $A$.
4. The two-arm example illustrates the difference between current reward and future survival. A diagram adds little.
5. The intermediate claims are numbered. Short descriptive names for the overlap, delayed-loss and potential lemmas would help readers locate them.
6. The constants and order of limits can be reconstructed directly. The prior example's segment length follows from the same formula.
7. The notation load is modest. Distinguish the segment constant from state $B$, for example with a subscript.
8. The feedback intuition precedes the rigorous drift estimate. The conditioning convention should change explicitly before telescoping.
9. The division into the arm, the one-step bound and consequences is easy to follow. Make the return to the original table explicit in Corollary 6.
10. The proof stands on its own. The verification section separates the time-dependent state-feedback claim from the paper-only extensions.
11. This independent review records the requested changes. The rendered text, equations, table and references were legible without clipping or overlap.
12. This focused correction addresses the significant prior-work and scope issues in this manuscript. It retains the distinction between the two constructions and makes no claim of first discovery.

## Resolution

**29 December 2026 UTC.** After submitting the independent verdict, the same agent incorporated these edits at the coordinator's request.

- Corollary 6 now specifies the reward table in §2 and zero reward at $D$. The proof cites the earlier estimate (S7) and the reservation argument where they enter the reasoning. The README and literature note identify the scope of the limit.
- Theorem 1 and the README specify expected time averages. Section 3 confines conditioning to the two lemmas that precede the averaging step. It explains why the potential treats excess live arms differently when no arm is in $A$.
- Lemmas 2–4 now have descriptive titles. Corollary 5 uses a subscript to distinguish the segment constant from state $B$ and shows the calculation of the earlier example's segment length.
- The links now point to v1 p. 9 and to v2 pp. 12 and 13 as appropriate. I inspected the rebuilt five-page PDF, including the new cross-reference and citations on p. 4. All pages were legible. The changes leave the formal sources and archive unchanged.
