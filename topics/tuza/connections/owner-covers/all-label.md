# A common lower bound on duplicate payments

Strengthening of [the redirection argument](redirect.md), including [labels with nonuniform neighbors](blocks.md). [Independent review](slots-review.md) passed after correction of the maximizing index in the final estimate. No formal verification.

Consider one label with $h$ preferred positions. Suppose their units are distinct and each of these units has at most one retained mark per packed spoke. The retained marks in other units may have arbitrary multiplicities. Under the same cut rule the expected duplicate savings on this label are at least

$$
D_h^*=h/4-1+(3/4)^h.
$$

This applies to the priority selections in the cut, regardless of any later decision to omit eligible positions. Dropping competing requests at other labels only helps.

## Proof

Use the notation and same-label geometry in [Section 2 of the redirection proof](redirect.md#2-independence-at-a-common-label). Let $S$ index the preferred requests on this label. Conditional on $S$, all vertex bits other than the $x_i$ remain independent and fair. Recover the bit at $x_i$ from that at $b_i$, complementing exactly for $i\in S$. We use only units with $i\in S$.

For each of the two other packed edges at unit $U_i$ take a single upper comparison indicator, as in [the two-position calculation](blocks.md#1-improve-the-duplicate-savings-at-h2). If a mark is present, its request requires different bits on a vertex $y$ in the unit's packed face and a fixed vertex $z$ outside the unit. Use that inequality as an upper indicator. For an absent mark use a fresh independent fair indicator. Let $J_i$ be their sum. Each nonfresh indicator remains fair, since if $y=x_i$ then $z\ne b_i$ by disjointness of outside pairs in a packed face. Moreover $z$ is outside **all** units of our label. To see this, if it belonged to another unit it would be private there. The edge $yz$ would belong to the residual graph if $y$ is a label endpoint. Otherwise $yz$ would have both label endpoints as common neighbors in the residual graph. Neither is possible for an owner's edge.

Given the vertex bits and the fresh indicators, our candidate's selection probability is at least $1-J_i/2$. Keep only a randomly thinned selection with exactly this conditional probability, independently at the different units. This can be done by retaining an actual selection with probability equal to the desired probability divided by the actual conditional probability, taking zero whenever both are zero. Dropping selections cannot increase the count of duplicates. This is a lower bound for each label separately, so no common thinning across different labels is required.

For $s=|S|$ the expected number of retained selections is $s/2$. The probability of none is at least $2^{-s}$. Indeed, it is the conditional expectation of

$$
\prod_{i\in S}(J_i/2).
$$

Expand the product as an average over the choices of one indicator per unit. Each of the resulting systems of $s$ binary conditions is consistent. Give all exterior vertices bit zero, and all vertices of the same-label units other than the $x_i$ bit one. Recover the $x_i$ by the conditional rule. In particular every $x_i$ with $i\in S$ has bit one. Thus every required comparison is true, and all required fresh indicators can also be set to one. A consistent system of $s$ affine binary equations on independent fair bits holds with probability at least $2^{-s}$ by its rank. This proves the probability bound.

For a count $T$, $\max(T-1,0)=T-1+\mathbf 1_{T=0}$. Thus the expected duplicate saving conditional on $S$ is at least $s/2-1+2^{-s}$. Averaging the independent fair request indicators gives $D_h^*$.

## Application to unrestricted ordinary-only units

Suppose all participating pair owners are uniform. Retain two marks at every chosen owner, including each preferred position. In units with at least one preferred position suppose the retained spokes are distinct. Allow arbitrary repetitions at every other unit. Then $\tau(G)\le 2k+m$.

Use the same cut. Allocate $1/6$ to each preferred slot and $5/72$ to every other retained position. This covers the expected charges, by the previous mixed-unit calculation and the [arbitrary multiplicity fee estimate](checkpoint.md#the-cut-cover) for units with no preferred positions. The chosen owners without preferred positions cost at most $3/2+1/4+10/72<2$ each. Every preferred owner now requires saving $1/6+5/72=17/72$.

At each label omit a largest matching of the eligible preferred edges. Two edges of such a matching cannot be the two positions of a pair demand. Together with $D_h^*$ we need expected matching size at least

$$
1-h/72-(3/4)^h.
$$

For one, two or three positions, or when all edges share a vertex, [the single-omission estimate](redirect.md#4-omitting-a-preferred-position) suffices. For three positions even the exceptional triangle needs only $1-3/72-(3/4)^3<9/16$. If $h\ge4$ and the edges have no common vertex, there exist two disjoint edges. Both are eligible with probability $1/16$, giving a second omission on that event in addition to the single-omission estimate.

For $h=4,5$ this yields at least $43/64+1/16$ and $95/128+1/16$, respectively. For $h\ge6$ the single-omission estimate improves to $193/256$. Indeed take six edges. If their spanning forest has at least four edges, take four forest edges and a fifth edge. These give either a forest or a unique cycle. As in the earlier calculation $\mathbb E[2^{-C}]$ on those five edges is at most $(3/4)^5+(1/4)^3(3/4)^2=63/256$. If a spanning forest has at most three edges, the six edges must form a four-clique. There $\mathbb E[2^{-C}]=(2+8/8+6/16)/16=27/128$. Both cases suffice.

When $h\ge6$ and there is no common vertex, at least two different pairs of disjoint preferred edges are available. Indeed, if $ab,cd$ were the only disjoint pair, every other edge would join one of $a,b$ to one of $c,d$. Among any three such edges a further disjoint pair occurs. Each disjoint pair is simultaneously eligible with probability $1/16$. For both pairs to be eligible, three distinct edges would have to be eligible. Their probability is at most $1/64$, since three edges either form a forest with independent crossing bits or form a triangle that cannot have all edges crossing. In the former case the three independent private bit comparisons contribute a further factor $1/8$. Thus a second omission occurs with probability at least $7/64$.

This yields at least $193/256+7/64=221/256$. The required bound $1-h/72-(3/4)^h$ is maximized at $h=11$, since its successive difference is $(3/4)^h/4-1/72$, and its maximum $30387245/37748736$ is below $221/256$. The four- and five-position estimates also exceed their respective requirements. This closes the budget.
