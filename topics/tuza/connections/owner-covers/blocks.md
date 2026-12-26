# Preferred positions with nonuniform neighbors

Extension of [the redirection argument](redirect.md). [Independent agent-assisted review](isolated-review.md) passed. No formal verification.

## Scope

A participating owner is uniform if all its pair demands use one position, called its preferred position. For a nonuniform owner the two demands use two different positions and share one connector. Assume that no demand joins two nonuniform owners. This is the only place where the separate exchange excluding such a pair is needed.

Retain two marks at each chosen owner, including every position used in a pair demand. Assume the retained spokes are distinct. Apply the purchases of the redirection argument, treating nonuniform owners just like owners with no preferred position. These ordinary owners have a spare allowance of $2-(3/2+1/4+10/96)=7/48$ each. Assign $7/96$ to each of the two demands of every nonuniform owner.

Here we prove that a label with $h\ge2$ preferred positions can meet all its pair obligations within this budget. The cases with no nonuniform neighbors follow from the redirection argument. This note addresses the positive number $j$ of demands at this label involving a nonuniform owner. The case $h=1$ requires a separate correction.

## 1. Improve the duplicate savings at $h=2$

Write $U_i=\lbrace x_i,t_i,p,q\rbrace$ for the two units with the same label $pq$ and use the notation of [Section 2](redirect.md#2-independence-at-a-common-label). Suppose both preferred positions make requests. This event has probability $1/4$. We show that the conditional probability of selecting both requests is at least $1/4$. This improves the duplicate savings at $h=2$ to $1/16$.

For each of the other two possible request slots of the packed face at $U_i$ dominate the actual request indicator by one inequality indicator on vertex bits. For an absent slot take zero. Otherwise its requesting owner has a vertex $y$ in the packed face and two vertices outside $U_i$. For some such outside vertex $z$ the request requires different bits on $y,z$. For a competing preferred request this is exactly the request condition. For an ordinary request we keep just one of the two required comparisons. Let $J_i$ be the sum of these two upper indicators at $U_i$. Given all vertex bits the probability that our preferred request is selected is at least $1-J_i/2$. This expression is zero if both other slots might compete. The random tie choices in the two units are independent.

The following geometric facts control these upper indicators.

* Both outside vertices of a competing owner at $U_i$ lie outside $U_{3-i}$ as well. Otherwise one of them is a private vertex of $U_{3-i}$. Its edge to $y$ would be in the residual graph if $y$ is a label endpoint. Otherwise that edge would have both $p,q$ as common neighbors in the residual graph, contradicting uniqueness of the tip.
* The vertex $b_i$ in the preferred request comparison $\chi(x_i)\ne\chi(b_i)$ is outside both units for the same reason, using the owner edge $x_i b_i$. No competing comparison in $U_i$ uses $b_i$ because the outside pairs of owners at a packed face are disjoint.

Write $\chi$ for the bit function. A comparison below such as $\chi(x_i)\ne\chi(b_i)$ tests the bits of different vertices. Under the conditioning substitute the complement of the bit at $b_i$ for the bit at $x_i$, for $i=1,2$. The remaining bits are independent and fair, even if $b_1=b_2$. Each nonzero comparison indicator is fair because its endpoints remain distinct.

An upper indicator at $U_1$ and one at $U_2$ have nonnegative covariance after the substitution. On distinct unordered pairs of bits the comparisons are independent, even when the pairs share one bit. On identical pairs the only possible negative covariance would require exactly one of the two comparisons to have changed parity. This is impossible. A comparison with changed parity uses $x_i$ before the substitution and has both endpoints outside the two units afterwards. An unchanged one still has an endpoint in a unit. Consequently

$$
\mathbb E[(1-J_1/2)(1-J_2/2)]\ge
(1-\mathbb E[J_1]/2)(1-\mathbb E[J_2]/2)\ge1/4
$$

under the conditioning. This proves the claimed improvement. Dropping some competing requests elsewhere does not reduce this guarantee. The same monotonicity holds for the conditional bounds used at larger labels.

## 2. Unblocked omissions

Call an eligible preferred position **unblocked** if the nonuniform owner edge in each of its demands to nonuniform owners is uncut. Suppose preferred position $i$ has $j_i$ such neighbors. Then $\sum_i j_i=j$. Its probability of being unblocked and eligible is

$$
p_i=2^{-2-j_i}.
$$

Indeed, the nonuniform positions attached to a preferred edge $ab$ are distinct edges, each from $a$ or $b$ to a new vertex. No outside vertex can occur at both ends. If $av$ occurs, then $bv$ is a connector in the residual graph. It cannot also be an owner edge. Each nonuniform position belongs to only one pair demand since its owner has just two, on distinct positions. The preferred edge and these incident edges form a tree. They therefore have independent crossing indicators. The bit at the private vertex $x_i$ is independent of all these indicators by the same-label argument in [Section 2](redirect.md#2-independence-at-a-common-label), since the nonuniform positions on this label also have retained spokes. This gives the formula.

If preferred positions $ab,ac$ themselves form a demand, their unblocked eligibility events are independent. The connector $bc$ is in the residual graph. Every nonuniform position paired to either edge has its new vertex outside $\lbrace a,b,c\rbrace$. No such vertex $v$ can serve both sides. Two uses of $av$ would repeat one nonuniform position. A use at $a$ and one at $b$ or $c$ would require $av$ to be both an owner edge and a connector. Uses at $b$ and $c$ would create the demand $bcv$ because $bc$ is in the residual graph. The two edges $bv,cv$ must belong to different owners since $bc$ is not an owner edge. The extra demand would repeat their nonuniform positions. Thus the graph of the two preferred edges and all the required nonuniform edges remains a tree. The two private bits are again independent of this tree and each other.

Within any selected subset of the preferred positions try to omit every unblocked eligible position. For every demand between two attempted omissions restore one of its positions, ignoring demands already covered. This costs at most one per such conflict. Together with omitting nothing elsewhere at the label it gives an expected saving of at least

$$
B=\sum_i p_i-\sum_{i<l} p_i p_l
$$

over that subset. Only actual conflicts require the independence just proved. In the displayed lower bound we subtracted for all pairs.

## 3. The finite comparison

Let $T_h$ be the amount needed from omissions and the nonuniform allowance after duplicates. Use $T_2=3/8$ from Section 1. From the [previous calculation](redirect.md#5-budget) take $T_3=35/64$, $T_4=41/64$, $T_5=89/128$, and the uniform upper bound $T_h\le743/1024$ for $h\ge6$. We need

$$
B+7j/96\ge T_h.
$$

For $j\ge10$ even zero omissions suffice. If $h\ge6$ and $j=1$, at least five preferred positions have no nonuniform neighbors. Apply the [five-edge bound](redirect.md#4-omitting-a-preferred-position) to those alone to save at least $95/128$.

For all other cases take $n=\min(4,h)$ positions with the smallest $j_i$. Their sum is at most $K=\lfloor nj/h\rfloor$. For $h\ge6$ use the weaker upper bound $K=\lfloor4j/6\rfloor$. Since each $p_i\le1/4$ and $n\le4$, increasing any $p_i$ increases $B$. We may therefore increase the chosen $j_i$ until their sum is $K$. At fixed sum $B$ is minimized by making the $j_i$ differ by at most one. Indeed for a given pair their product $p_i p_l$ is fixed, and their sum has the positive coefficient $1-\sum_{q\ne i,l}p_q$. Balancing their counts decreases the sum of the two powers of $1/2$.

Here are the resulting minima over $1\le j\le9$, using the separate estimate for $h\ge6$, $j=1$.

| $h$ | Minimum of $B+7j/96-T_h$ or its stated lower bound | A minimizing $j$ |
| --- | --- | --- |
| 2 | $1/192$ | 2 |
| 3 | $0$ | 3 |
| 4 | $5/192$ | 1 |
| 5 | $1/384$ | 1 |
| $\ge6$ | $43/3072$ | 2 |

For exact reproduction use Python 3.10 or later with assertions enabled. Run `python3 -B block-check.py` and compare its output with [the log](block-check.log). The columns in the [checker](block-check.py) give the row number, target, minimum and a minimizing $j$. This proves the budget at all labels with at least two preferred positions.
