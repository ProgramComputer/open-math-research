# Repetitions away from preferred spokes

Partial theorem for Tuza’s conjecture, 25 December 2026. [Independent review](slots-review.md) passed. No formal verification.

Use the setting of [the redirection theorem](redirect.md). Suppose all owners with pair demands are uniform. At each chosen owner retain two marked positions, including the preferred one when present. Assume that no other retained position uses the same packed spoke as a preferred position.

Then $\tau(G)\le2k+m$. Repetitions at the other packed spokes are unrestricted, including the other two spokes of a packed face containing a preferred position.

The proof strengthens the [previous repetition allowance](all-label.md) by handling the mixed units. We need both an expected selection count and a lower bound for the probability of no selections at a label. The latter prevents overcharging the first selected unit for a given label.

## 1. Charges

Apply the purchases of the redirection theorem. For charging and selecting, combine all requests on a given packed edge into one request whenever at least one of its positions makes a request. Call a retained position ordinary when it is not preferred. Set $q=5/72$ and $p_g=1-(3/4)^g$. A packed edge supporting $g$ ordinary positions and no preferred position receives a request with probability $p_g$. Within a face all the individual request indicators are independent by the disjointness of the outside pairs, as in the previous cut proofs. Each preferred position makes a request with probability $1/2$.

Allow charge $q$ per ordinary position and $1/6$ per preferred position. Faces with no preferred positions are handled by [the previous fee bound](checkpoint.md#the-cut-cover). In a unit with three preferred positions the expected charge is $1/2$. If there are two preferred positions and the remaining slot supports $g$ ordinary positions, it is $1/4+p_g/2\le1/3+gq$. If there is one preferred position and no more than one other occupied slot it is $p_g/2\le1/6+gq$. For both inequalities it suffices to inspect $0\le g<8$, since the right sides for $g\ge8$ dominate even the left sides with $p_g=1$.

Call a unit special when it has a single preferred position and the two other packed edges support $g,l\ge1$ ordinary positions. Set $x=p_gp_l$. Here the expected charge is $C=(p_g+p_l)/2$. Whenever the preferred position makes a request, select it unless both other packed edges receive requests, as in the priority rule. The selection probability is $G=(1-x)/2$. We will count its potential duplicate saving together with its charge. Relative to ordinary unit estimates the extra margin is

$$
a=G-C+(g+l)q-1/12
=5/12+(g+l)q-(p_g+p_l+p_gp_l)/2.
$$

Indeed $1/12=1/4-1/6$ is the difference between the expected selection count of a nonspecial preferred position used below and its allowed charge.

## 2. Selection probabilities at a label

Fix a label with $n$ preferred positions of which $m_0$ are special. These positions belong to distinct units by hypothesis. As in [the common bound](all-label.md), condition on the subset $S$ of these positions with requests. For each unit with index in $S$ use the following selection rules. All choices are independent given the bits.

* At a unit with three preferred positions keep the original selection. The conditional probability of **not** selecting our candidate, given the bits, is the average of the two competing preferred request indicators. Each is one bit comparison.
* At a unit with two preferred positions ignore all selections when both preferred positions request their spokes. This only discards potential savings in the estimate. When exactly one does, select it as usual. Thus the nonselection indicator given our request is the other preferred request.
* At a nonspecial unit with exactly one preferred position select it when requested, then count it only with probability $1/2$ by an independent fair coin.
* At a special unit use the rule of Section 1. Its conditional nonselection probability given the preferred request is $x$. The local distribution is unchanged by conditioning on the other members of $S$, since no owner requesting in this unit uses their private vertices.

At each nonspecial position these rules count a selection with probability $1/4$ unconditionally. Dropping counts in our estimate cannot increase the number of duplicate payments.

Given $S$, let $s$ and $t$ count its nonspecial and special positions. The conditional probability that no selection is counted is at least $2^{-s}16^{-t}$. Use the consistency proof of [the common bound](all-label.md#proof). At a special unit require one specified ordinary position at each other packed edge to make a request. This ensures nonselection and uses just four bit comparisons, two per ordinary position. Each compares a vertex of the unit to a vertex outside all the units on this label. All required comparisons at all units are consistent by that same proof. Expanding the averages of competing request indicators at the other units, every term specifies at most $s+4t$ consistent binary equations. When $S$ consists of a single special position $i$, improve the lower bound $1/16$ to the exact $x_i$.

Averaging the fair independent request bits yields the following lower bound for the probability of no counted selection.

$$
(3/4)^{n-m_0}(17/32)^{m_0}+
2^{-n}\sum_{i\ \mathrm{special}}(x_i-1/16).
$$

## 3. Total cost

A chosen owner without a preferred position costs at most $3/2+1/4+2q<2$. In a label let $M$ be the expected size of a largest matching of eligible positions. Make those omissions. The geometric and eligibility estimates of [the common bound](all-label.md#application-to-unrestricted-ordinary-only-units) remain valid because the preferred spokes are distinct. The expected savings from duplicate payments are at least the expected counted selections minus one plus the preceding probability of none. Consequently the required saving of $1/6+q=17/72$ per preferred position, adjusted for the special charges, follows from

$$
M-1+n/72+(3/4)^{n-m_0}(17/32)^{m_0}
+\sum_{i\ \mathrm{special}}\left(a_i+2^{-n}(x_i-1/16)\right)\ge0.
$$

For $m_0=0$ this was already shown in the common bound. For $m_0\ge1$ we use the [exact comparison](slots.py) below. Each $a_i\ge1/20$. Thus for $n\ge7$ even $M\ge221/256$ and $n/72+1/20$ suffice. For $1\le n\le6$ the lower bounds on $M$ are respectively

$$
1/4,\quad 7/16,\quad 9/16,\quad 175/256,\quad 781/1024,\quad3367/4096.
$$

These are the smaller of the star bound and the general estimate for each size. In the two cases $n=1,2$ the star bound is exact for a matching of size at most one.

Use Python 3.10 or later with assertions enabled. Run `python3 -B slots.py` and compare its output with [the log](slots.log). The check first tests the two elementary charge estimates, then enumerates the 90 pairs $1\le g\le l$ with $g+l\le19$. For $g+l\ge20$ the lower bound $5/12+20q-3/2$ on $a_i$ exceeds the minima needed in all comparisons. Also $x_i\ge1/16$. For each of the six sizes the checker finds the least per-special-position margin and tests the displayed inequality for every $m_0$ from one through $n$. The final columns of the output give $n$, the minimum adjusted per-position margin, the lower bound on $M$, and the minimum total slack. All comparisons are strict. This proves the claim.
