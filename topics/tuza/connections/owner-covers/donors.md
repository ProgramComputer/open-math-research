# Repeated ordinary requests in the presence of nonuniform owners

Partial theorem for Tuza’s conjecture, 25 December 2026. [Independent review](donors-review.md) passed. No formal verification.

## Statement and idea

Use the [packing setup](README.md), the [uniform and nonuniform pair classification](priority.md#1-classify-the-pair-demands) and the [exclusion of adjacent nonuniform owners](isolated.md#1-nonuniform-owners-form-an-independent-set). Retain two marked positions at every chosen owner, including every position used by a pair demand. A preferred position is the unique position of a uniform owner used in pair demands. Every other retained position is ordinary. Each nonuniform owner has two ordinary positions in pair demands.

**Theorem.** Suppose that at every packed unit face receiving a preferred position, no two retained positions use the same spoke. There is no multiplicity restriction on the other packed faces. Then $\tau(G)\le2k+m$.

The proof uses [the redirected cut](redirect.md). Every nonuniform owner restricts the omissions at its two uniform neighbors. Each of its positions also supplies a request on the same label as the corresponding neighbor. Selecting both requests buys the label edge twice. We prove that joint selection is frequent enough to pay for these additional restrictions, even when other positions request the same ordinary spoke.

A **slot** is a packed edge of a unit face. It receives all retained positions opposite that edge. A **donor slot** receives at least one position used in a pair demand by a nonuniform owner. A donor slot belongs to a four-clique by the first pair exchange. For each donor slot fix one such position and its preferred partner. Distinct positions using the same slot necessarily have the same label when they arise in pair demands.

## 1. Unit purchases

Buy all three edges of every unchosen exceptional owner. At the chosen owners buy all uncut positions, meaning positions whose endpoints receive equal independent fair bits. Use the two request rules of [the redirection proof](redirect.md#1-purchases-and-charges), treating each nonuniform owner as an owner without a preferred position. For an owner without a preferred position, buy the opposite spoke separately on the split with only the unretained position uncut. The uncut purchases cover all three-owner demands. Buy every crossing preferred position except for the omissions below. An ordinary request occurs with probability $1/4$, a preferred request with probability $1/2$. A slot is active if any of its positions makes a request. Within one packed face these individual request events are independent, including repeated requests.

In a four-clique with one or two active slots select one uniformly, buy the selected spoke and its opposite edge, and add the other requested spoke if present. Use one exception. When the unit has no preferred position and exactly one donor slot, select that slot whenever it is active and at most two slots are active. If all three slots are active buy the packed face. With no active slot use any opposite pair. Choose ties independently across units. As before the charge above the unit budget is one per face with at least two active slots. Use the previous rule for five-cliques.

The [common duplicate bound](all-label.md#proof) among preferred selections is unchanged. Indeed, in units with a preferred position no retained spoke repeats by hypothesis. The conditional probability of selecting a particular requesting preferred position is $1-(J_1+J_2)/2$ with $J_1,J_2$ the actual activity indicators of the competing slots. This still admits the lower comparison used there.

## 2. Joint selection at a pair

Fix a donor slot in a unit $V$ and the preferred partner in a unit $U$ of its chosen representative. Write $A$ for the conditional probability, given all vertex bits, of selecting the donor slot. We claim

$$
\Pr(\text{both slots selected})\ge\frac14\mathbb E[A].
$$

The proof must account for vertices that occur in requests at both units.

Use the notation $X=abx$ for the uniform owner, with tip $t$, preferred position $ab$ and second retained position $bx$. Its preferred request is the event $E$ that the bits at $x,b$ differ. Use $Y$ for the nonuniform owner, with private vertex $z$ opposite the pair position, tip $v$ and new terminal $d$ outside $X$. The pair position of $Y$ is $ad$ or $bd$. The units have vertex sets

$$
U=\lbrace x,t,p,q\rbrace,\qquad V=\lbrace z,v,p,q\rbrace.
$$

The label $pq$ is opposite the two spokes $xt,zv$.

We first record four separation facts.

1. No outside terminal of any owner requesting at either face belongs to either unit. This follows from the same-label argument in [the common bound](all-label.md#proof). In particular $x,t$ occur in no owner requesting at $V$ and $z,v$ occur in none requesting at $U$.
2. The new terminal $d$ does not occur in any competitor at $U$, by [independence at the opposite face](isolated.md#2-independence-at-the-opposite-face). Its geometric proof only uses uniformity of $X$ and so applies without restrictions on repetitions at $V$.
3. If the position of $Y$ is $ad$, the vertex $b$ occurs in no owner requesting at $V$. In this case $bd$ is the connector. The vertex $b$ is outside both units by fact 1. If an owner through $b$ meets the packed face of $V$ at $v$, the edge $bv$ has common neighbor $d$ in the residual graph, forcing the tip $d$ outside the face. If it meets the face at a label endpoint, say $p$, the common neighbor $t$ of $b,p$ forces its tip outside that face. If it meets the face at $z$, its tip cannot be $v$ because the demand $bdz$ would have equal tips, contrary to the first pair exchange. Its tip cannot be a label endpoint $p$ either, as then $bp$ would be in the residual graph and $p$ would be a second common neighbor for the owner edge $bx$.
4. If a competing owner meets the face in $U$ at a label endpoint $p$, neither of its exterior vertices can occur in a requesting owner at $V$. For such an exterior vertex $w$, the latter owner's tip would be a vertex of $V$ adjacent to $w$ in the residual graph. It cannot equal $p$ since $pw$ is an owner edge. Otherwise it is a common residual neighbor of $p,w$ and must be the competing owner's tip. This is impossible since the packed face of $U$ contains $p$ and not $q$, and the two units share only $p,q$.

For a competitor of our preferred slot in $U$, let $J$ be the indicator of a necessary bit inequality between its packed-face terminal $y$ and one of its exterior vertices $w$. For an empty slot take zero. We will prove

$$
\mathbb E[\mathbf1_E J A]\le\tfrac14\mathbb E[A].
$$

For $y=t$ the bit at $t$ is independent of the other relevant bits, by fact 1. For $y$ a label endpoint use the bit at $w$ and fact 4. In both cases the comparison is fair conditional on $E$ and all bits determining $A$. Also $\mathbb E[\mathbf1_E A]=\mathbb E[A]/2$ by independence of the bit at $x$.

It remains to consider $y=x$. The exterior vertex $w$ is distinct from $b$ by disjointness of outside pairs in the same face. Exposing $x$ last gives

$$
\mathbb E[\mathbf1_E J A]=\tfrac12\mathbb E[A \mathbf1_{b\sim w}],
$$

where $\sim$ means equality of bits. When $Y$ uses $ad$, fact 3 makes the comparison $b\sim w$ fair independently of $A$.

Suppose now $Y$ uses $bd$. By facts 1 and 2 and disjointness at $U$, $w$ is outside $V$ and different from $b,d$. The bits at $b,d$ occur only in the request at $Y$ among all requests at $V$. Conditional on the other bits write

$$
A=A_0+\Delta \mathbf1_{b\sim d,\ b\not\sim z}.
$$

Here $\Delta\ge0$ is the increase in selection probability when the representative request is switched on. It vanishes when another request already activates its slot. Otherwise it is one minus half the number of other active slots, or in the priority exception it is one unless both other slots are active. In either case $\Delta$ is nonincreasing in every other individual request.

Average over the two fair bits at $b,d$. The constant term cancels in the following difference.

$$
\mathbb E[A(2\mathbf1_{b\sim w}-1)]
=\tfrac14\mathbb E[\Delta(2\mathbf1_{w\not\sim z}-1)]\le0.
$$

To verify the inequality, $w$ occurs in at most one other requesting owner at $V$ by disjointness at the face. If none, its bit is independent of $\Delta$. Otherwise let $u$ be that owner's packed-face terminal. Conditional on the face bits and the bit at $w$, the probability of its request is nondecreasing in $\mathbf1_{w\not\sim u}$. All other request probabilities are constant and their events are independent of this request under the conditioning. Thus the conditional mean of $\Delta$ is a nonincreasing function of that indicator alone. When $u=z$ this proves the sign by averaging the two values of the fair indicator. Otherwise $\mathbf1_{w\not\sim z}$ is independent of $\mathbf1_{w\not\sim u}$ and the expectation is zero.

This proves the required comparison estimate in every case. Conditional on the bits the two selections use independent tie choices. The preferred selection has conditional probability at least $\mathbf1_E(1-(J_1+J_2)/2)$ using the two upper indicators. Multiplying by $A$ and averaging proves the claim.

## 3. Allocate the savings

Give each preferred slot an allowance $1/6$ and each ordinary position an allowance $q_0=5/72$. After crediting the joint selections in Section 2, the allowances cover every face's expected charge and return an additional $1/18$ per donor slot.

Here are the local details for this claim. For activity probabilities $u_1,u_2,u_3$ the charge probability is

$$
C=u_1u_2+u_1u_3+u_2u_3-2u_1u_2u_3.
$$

A preferred slot has probability $1/2$ and an ordinary slot with $g$ positions has probability $1-(3/4)^g$. Write $W$ for the sum of donor selection probabilities at this face. For a donor slot $i$ with other slots $j,l$ its contribution is $u_i(1-(u_j+u_l)/2)$, or $u_i(1-u_j u_l)$ in the priority exception. If $H$ counts preferred slots, $N$ ordinary positions and $D$ donor slots, the needed inequality is

$$
C+D/18\le H/6+Nq_0+W/4.
$$

Without donors this is the ordinary charge estimate from [the common bound](all-label.md#application-to-unrestricted-ordinary-only-units). With donors it is an exact finite comparison. If $N\ge17$, even $Nq_0\ge1+3/18$ suffices. Otherwise each slot either has one preferred position or carries a nonnegative ordinary count and a flag for whether any position there is a nonuniform pair position. A positive preferred count requires all ordinary counts at most one. The [checker](donor-check.py) enumerates all such triples up to permutation, proving the inequality.

There is no double counting. For each label, first count duplicates among the selected preferred slots. Every selected donor slot whose fixed partner was selected gives one more duplicate on that label. This remains valid if several donor slots use the same preferred partner.

## 4. When can two nonuniform positions use one donor slot?

Two such positions cannot be paired to the very same preferred position or to preferred positions joined by a demand.

Indeed let the common packed spoke be $xt$. The two nonuniform positions are disjoint physical edges by disjointness of exterior pairs at a packed face. Their two owners have either the same private vertex $x$ and tip $t$, or reversed roles for $x,t$. A nonuniform position $rd$ paired to preferred position $rs$ has connector $sd$. Its second demand uses its own edge from $d$ to the private vertex and requires the edge from $s$ to that private vertex to belong to a chosen owner.

If the second nonuniform position meets the first preferred edge at $s$, its owner either supplies this required edge, giving adjacent nonuniform owners, or has that edge as a residual spoke, impossible. This excludes both positions meeting a single preferred edge. For two preferred positions $ab,ac$ forming a demand it also excludes either nonuniform position meeting the preferred pair at $a$. For example, if the first meets $ab$ at $a$ and the second meets $ac$ at $c$, then the first meets the second preferred edge at its other endpoint $a$. Apply the preceding argument starting with the second position.

The remaining possibility uses $b,c$ respectively. With equal private vertex $x$, the two nonuniform owners supply $bx,cx$ with connector $bc$, again giving adjacent nonuniform owners. With reversed roles, the second owner supplies $ct$ with tip $x$, but $bc$ and $bt$ are residual edges. This gives a second common neighbor $b$ for $c,t$, contrary to uniqueness.

## 5. Omit positions and close the budget

At one label let $h$ count preferred positions, $j$ the demands between them and nonuniform positions, and $d$ the distinct donor slots carrying those positions. Here $h\ge1$. Each nonuniform owner costs at most $3/2+1/4+2q_0=2-1/9$ before counting the extra donor credits. Split the $1/9$ between its two demands. Thus this label receives at least $(j+d)/18$ in total. Other ordinary owners also cost less than two. The preferred positions need to save $17/72$ each. By [the common duplicate estimate](all-label.md#proof), after the preferred duplicates the required remaining saving at this label is at most

$$
T_h=1-h/72-(3/4)^h.
$$

If $j=0$ use the matching omissions in [the same proof](all-label.md#application-to-unrestricted-ordinary-only-units). Otherwise use the unblocked positions of [the larger-label argument](blocks.md#2-unblocked-omissions). Its tree calculation still applies. The private vertices of the preferred positions are distinct and lie outside all these unblocked trees because each corresponding donor slot is in a different unit from every preferred slot on this label. The repeated use of a donor slot does not alter the distinct physical edges or any of the required probabilities.

For $n=\min(h,4)$ and $K=\lfloor nj/h\rfloor$ set $p_i=2^{-2-\lfloor(K+i)/n\rfloor}$ for $0\le i<n$. By the [balancing argument](blocks.md#3-the-finite-comparison) the omission saving is at least

$$
B=\sum_i p_i-\sum_{i<l}p_i p_l .
$$

Alternatively use only positions with no nonuniform neighbors. At least $h-j$ exist. Thus if $h-j\ge5$, the saving from one omission is at least $95/128$. This suffices since $95/128+2/18>\max_h T_h$. Also $j\ge15$ suffices with no omissions. Here $T_h$ is largest at $h=11$ by its successive differences.

It remains to test $1\le j\le14$, $1\le h\le18$. Use the better of $B$ and the [single-omission estimate](redirect.md#4-omitting-a-preferred-position) on $\max(0,h-j)$ positions. By Section 4, $d\ge2$ whenever $j>h$. Otherwise use $d\ge1$. For $h=j=2$ split into two cases. Two distinct donor slots give the general estimate with $d=2$. With one slot, Section 4 implies that both preferred positions have exactly one nonuniform neighbor and do not form a demand with each other. We can omit both whenever each is individually unblocked and eligible, gaining $1/8+1/8=1/4$ in expectation.

The checker verifies that the omission bound plus $(j+d)/18$ covers $T_h$ in all 252 rows. Consequently the expected size is at most $2k+m$.

## Reproduction

Use Python 3.10 or later with assertions enabled. Run `python3 -B donor-check.py` and compare its output with [the recorded log](donor-check.log). The six unit rows give $H,D$, the number of slot triples and minimum slack. The final line gives the label row count and a minimizing triple of slack, $h$ and $j$. The zero at $h=j=1$ is included in the exact comparison.
