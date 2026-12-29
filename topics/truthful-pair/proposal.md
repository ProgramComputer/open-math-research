# The exact finite-population social cost of two truthful facilities

## Question and result

Kanellopoulos and Voudouris ask for the exact optimal approximation ratio at each population size in [§5, p. 38 of their preprint](https://arxiv.org/pdf/2610.18006v1#page=38). We use the model of their §2. The agents have private positions in an arbitrary metric space. The finite public set of candidate sites has at least two elements. There are two labeled facilities, which must occupy different sites. Every agent publicly approves a nonempty subset of the facilities and incurs the sum of her distances to the approved sites. Social cost is the sum of these costs. A deterministic strategyproof rule prevents any single agent from reducing her cost by changing her own position report. A universally strategyproof mechanism draws a deterministic strategyproof rule independently of the private reports.

**Theorem 1 (proposed).** Let $n\ge 2$, $h=\lceil n/2\rceil$, and $l=\lfloor n/2\rfloor$. Among universally strategyproof mechanisms, the smallest factor guaranteeing that expected social cost is at most that factor times optimal social cost, on every instance with $n$ agents, is

$$
R_n=3+2\frac{hl-n}{h^2+l^2}.
$$

For even $n$ this gives $4-4/n$. For odd $n$ it gives $4-(4n+2)/(n^2+1)$. The factor holds also when the optimal social cost is zero, where it requires zero expected social cost.

The proof sharpens the serial and pair mechanisms and the four-site lower bound of Kanellopoulos and Voudouris, §4.2, especially Lemma 4.10 and Theorems 4.11–4.12. Their bounds give the limiting constant 4, including the lower bound for even populations. For fixed sizes the selected agents cost less than the general triangle-inequality estimate charges them. Keeping these savings allows a choice of weights for which agents approving both facilities never increase the worst-case guarantee. When all approvals are singletons, an unequal draw of the first facility matches a correspondingly weighted version of the four-site obstruction. Balanced group sizes are worst.

## 1. The three basic mechanisms

Write $A,B,D$ for the agents approving only facility 1, only facility 2 and both, with counts $a,b,c$. Thus $n=a+b+c$. For a comparator pair of different sites $(o_1,o_2)$, write

$$
X=\sum_{i\in A} d(i,o_1),\quad
Y=\sum_{i\in B} d(i,o_2),\quad
Z_j=\sum_{i\in D}d(i,o_j).
$$

Here $d(i,o_j)$ uses the true position of agent $i$. Put $S=X+Y+Z_1+Z_2$. We bound half of the expected excess cost over $S$. This removes a common factor of two from the triangle inequalities. For $k\ge1$ let $u_k=1-1/k$.

Fix a public tie order on the sites. Use the following mechanisms only when their sampling groups are nonempty.

* $T_1$ first samples an agent $i$ uniformly from $A$ and puts facility 1 at her nearest site. It then samples an independent uniform agent $j$ from $B\cup D$ and puts facility 2 at her nearest remaining site. $T_2$ reverses the roles.
* $P$ samples a uniform agent $i$ from $D$, uses her two nearest distinct sites, and assigns the two labels by a fair coin independent of all positions.

Each fixed draw is strategyproof. The first representative in a serial draw approves only the first facility. The second representative faces a fixed remaining menu and cannot affect the first site, even if she approves both facilities. The representative in the pair rule wants a pair minimizing the sum of her two distances, regardless of orientation. Other agents have no influence.

**Lemma 2 (accounting for the representatives).** The following rows give upper bounds on half of the expected excess cost, by taking the dot product with $(X,Y,Z_1,Z_2)$.

| Rule | $X$ | $Y$ | $Z_1$ | $Z_2$ |
|---|---|---|---|---|
| $T_1$ | $(n+c-1)/a$ | $u_{b+c}$ | $0$ | $u_{b+c}$ |
| $T_2$ | $u_{a+c}$ | $(n+c-1)/b$ | $u_{a+c}$ | $0$ |
| $P$ | $0$ | $0$ | $(4c-4+3a+b)/(4c)$ | $(4c-4+a+3b)/(4c)$ |

*Proof.* For $T_1$ write $x=d(i,o_1)$ and $y=d(j,o_2)$, with chosen sites $w_1,w_2$. Then $d(o_1,w_1)\le 2x$. Each of the $a+c-1$ other approvers of the first facility loses at most $2x$ on that facility, and $i$ loses nothing. For the second facility, $j$ can choose $o_2$ unless $w_1=o_2$. In the latter case $o_1$ is available and $d(o_1,o_2)\le 2x$. Consequently $d(j,w_2)\le y+2x$, so $j$ loses at most $2x$ and each of the $b+c-1$ other approvers loses at most $2y+2x$. Half of the total excess is bounded by

$$
(a+c-1)x+(b+c)x+(b+c-1)y.
$$

Average using $\mathbb E x=X/a$ and $\mathbb E y=(Y+Z_2)/(b+c)$. This gives the first row. Interchanging labels gives the second.

For $P$, write $x=d(i,o_1)$ and $y=d(i,o_2)$. The two chosen sites have total distance from $i$ at most $x+y$. Thus $i$ loses nothing, and each of the other $c-1$ agents in $D$ loses at most $2(x+y)$ by routing from each comparator site through $i$ to the assigned site. Conditional on $i$, a singleton approver of facility 1 loses at most $x+(x+y)/2$ in expectation, and one approving facility 2 loses at most $y+(x+y)/2$. Divide by two and average using $\mathbb E x=Z_1/c$ and $\mathbb E y=Z_2/c$. This proves the last row. $\square$

## 2. Singleton approvals and the smallest population

Set

$$
L_n=(R_n-1)/2=1+\frac{hl-n}{h^2+l^2}.
$$

We will bound each nonzero column's coefficient by $L_n$. If only one facility has approvers, put it at the nearest site of a uniformly selected agent, and place the other at any remaining site. As in Lemma 2, half of the expected excess is at most $u_n S$. We have $u_n\le L_n$, since $n(hl-n)+(h^2+l^2)=(n-2)hl\ge0$.

Now suppose $c=0$ and $a,b>0$. Run $T_1,T_2$ with respective probabilities

$$
p=\frac{a^2-a+b}{a^2+b^2},\qquad 1-p=\frac{b^2-b+a}{a^2+b^2}.
$$

These nonnegative weights equalize the two coefficients. By Lemma 2 each is

$$
\frac{a-1+pb}{a}=\frac{b-1+(1-p)a}{b}
=1+\frac{ab-n}{a^2+b^2}.
$$

For $x=ab$ the last fraction is $(x-n)/(n^2-2x)$, nondecreasing in $x$ because $n(n-2)\ge0$. As $ab\le hl$, this proves the bound.

For $n=2$, we have $L_n=1/2$. If both agents approve both facilities, $P$ suffices by Lemma 2. If one agent approves both and the other approves one, the former selects her two closest sites and the latter takes the nearer of them for the facility she approves. Both have a best possible choice given their menu, and the former is indifferent to the orientation. If $x,y$ are the first agent's distances to the two comparator sites, with $x$ referring to the facility approved by the singleton, the first agent loses nothing. The singleton's cost increases by at most $x+\min(x,y)\le x+y$ by comparison with the first agent's closest site. Hence total cost is at most $2S$.

## 3. All mixed approval counts

Suppose $n\ge3$ and $c\ge1$. Define

$$
U=4a(a+2c),\quad V=4b(b+2c),\quad W=3c(n+4c+4),\qquad T=U+V+W.
$$

Choose $T_1,T_2,P$ with weights $U,V,W$ divided by $T$, omitting zero weights. The serial weights keep the quadratic dependence on the singleton counts from the preceding section. The extra weight on the pair rule handles losses on the first facility when there are many double approvals. The following computation verifies the proposed weights for every triple of counts.

**Lemma 3.** The weighted average of each applicable column of Lemma 2 is at most $L_n$.

*Proof.* For $3\le n\le5$ the largest weighted coefficients over the four columns and all $a,b\ge0$, $c\ge1$ with $a+b+c=n$ are as follows. These entries follow by substitution. [An exact check](small.py) runs through the indicated triples.

| $n$ | triples | maximum | $L_n$ |
|---|---|---|---|
| 3 | 6 | $99/130$ | $4/5$ |
| 4 | 10 | $9/10$ | $1$ |
| 5 | 15 | $304/309$ | $14/13$ |

Suppose $n\ge6$. Let $d=a-b$ in this calculation only. To control the shortfall of $L_n$ from $3/2$, observe that

$$
\frac32-L_n\le \frac2n+\frac1{n^2},\qquad
T=2n^2+7cn+6c^2+2d^2+12c.
$$

The first inequality follows from the even and odd formulas for $R_n$. Therefore

$$
\begin{aligned}
(3/2-L_n)T
&\le 4n+2+14c+\frac{12c^2+31c+4d^2}{n}
               +\frac{6c^2+12c+2d^2}{n^2}\\
&\le H:=4n+2+20c+3c^2+d^2.
\end{aligned}
$$

The last line uses $n\ge6$ in both denominators. For each column, let its slack be $3T/2$ minus its unnormalized weighted coefficient. It suffices to show slack at least $H$. By symmetry it suffices to treat $X$ and $Z_1$.

For $X$ with $a>0$ the slack is

$$
\begin{aligned}
\frac32 T-4(a+2c)(n+c-1)-4b(b+2c)u_{a+c}
&=2d^2+cn/2+6c^2+26c+4a+\frac{4b(b+2c)}{a+c}.
\end{aligned}
$$

The last two terms sum to $4(n-c)+4b(c-d)/(a+c)$. This is at least $4(n-c)-4|d|$, because $c-d<0$ implies $b/(a+c)\le1$. Hence the slack minus $H$ is at least

$$
d^2-4|d|+cn/2+3c^2+2c-2\ge -4+3+3+2-2>0.
$$

For $Z_1$ the slack is

$$
\begin{aligned}
&\frac32 T-4b(b+2c)u_{a+c}
-\frac34(n+4c+4)(4c-4+3a+b)\\
&=\frac{15}4 a^2+\frac54 b^2-3ab+
\frac{9}4 ac+\frac74 bc+\frac{15}2c^2-6a+21c+12
+\frac{4b(b+2c)}{a+c}.
\end{aligned}
$$

By $(2b-(a+c))^2\ge0$, the last term is at least $4b-a-c$. Subtracting $H$ leaves at least

$$
\frac{11}4 a^2+\frac14 b^2-ab
+\frac{9}4 ac+\frac74 bc+\frac92 c^2-11a-4c+10.
$$

Since $c\ge1$, this is at least

$$
Q-\frac{35}4 a+\frac74 b+\frac{21}2,
\qquad Q=\frac{11}4a^2+\frac14b^2-ab.
$$

If $b\le a$, then $Q-2a^2=(a-b)(3a-b)/4\ge0$. The minimum of $2a^2-35a/4$ is $-1225/128>-21/2$. If $b\ge a$, then $Q-7a^2/4=(b-2a)^2/4\ge0$, and $7a^2/4-7a\ge-7$. This proves the required inequalities. $\square$

Taking the comparator to be an optimal pair finishes the upper bound.

## 4. A small voting lemma

The lower bound needs only the ability of some voter to impose a site when all other voters have the same two sites at the top of their restricted rankings. We prove this consequence of the Gibbard–Satterthwaite theorem directly. It avoids using an external dictatorship theorem.

**Lemma 4.** Consider a deterministic strategyproof one-site choice rule on a finite nonempty set of voters. Each voter can independently submit a report inducing any strict ranking of a finite set of sites, and only reports inducing strict rankings are used. The range $E$ on this domain has at least three sites. For each ordered pair $x,y$ of different sites in $E$, some voter $i$ has the following property. If $i$ ranks $x$ first in $E$, and all others rank $y$ first and $x$ second in $E$, the rule selects $x$.

*Proof.* If a report change preserves every comparison in which the current winner defeats another site of $E$, the winner stays fixed. Indeed, any new winner would have to rank below the old winner in the original report by strategyproofness, and above it in the new report by the reverse strategyproofness inequality. Changing one voter at a time gives the same conclusion for a simultaneous change. In particular every site wins when everyone ranks it first in $E$, starting from a profile that realizes it. An alternative $z$ unanimously below a site $x$ in $E$ cannot win, since otherwise changing everyone to rank $x$ first and $z$ second would preserve $z$.

For each pair $x,y\in E$ of distinct sites and voter subset $S$, use a profile in which the voters in $S$ rank $x,y$ first and second, and the others rank $y,x$ first and second. The winner belongs to this pair by the unanimity property and is independent of the remaining ranks by preservation of the winner. Say that $S$ wins $x$ against $y$ if the winner is $x$. At any profile in which exactly the voters in $S$ rank $x$ above $y$, this implies $y$ cannot win. Otherwise moving the pair to the top would preserve $y$ and contradict the binary outcome.

Choose a smallest winning subset over all ordered pairs, say $S$ wins $x$ against $y$. This exists since the full set wins, and $S$ is nonempty by unanimity. Fix $i\in S$ and $z\in E$ distinct from $x,y$. Put all other sites last and use

| Voters | Ranking |
|---|---|
| $i$ | $x\succ y\succ z$ |
| $S\setminus\{i\}$ | $z\succ x\succ y$ |
| Outside $S$ | $y\succ z\succ x$ |

Site $y$ cannot win since $S$ wins $x$ against $y$. Site $z$ cannot win since the smaller set $S\setminus\{i\}$ does not win $z$ against $y$. Other sites are unanimously below $x$. Thus $x$ wins. Moving $x,z$ to the top preserves $x$, proving that $\{i\}$ wins $x$ against $z$.

A singleton win against one opponent propagates to every ordered pair. If $\{i\}$ wins $x$ against $y$, the same table with $S=\{i\}$ shows it wins $x$ against any third site $z$. For the other direction let $i$ rank $z\succ x\succ y$ and the others rank $y\succ z\succ x$, again with all remaining sites last. Site $y$ cannot win by the singleton win, and $x$ is unanimously below $z$. Hence $\{i\}$ wins $z$ against $y$. These two moves give all ordered pairs. In detail, first obtain $x$ against every other site. To obtain $u$ against any opponent for $u\ne x$, choose a third site $v$ distinct from $u,x$, pass from $x$ against $v$ to $u$ against $v$, then change the opponent. Finally, at a binary profile where $\{i\}$ wins, $i$ can freely reorder the sites below $x$ without changing the result. This proves the lemma. $\square$

## 5. A matching lower bound at every population

Take two singleton groups of sizes $a,b>0$, so $a+b=n$. We show that the factor from Section 2 for this fixed pair is optimal. Following the four-site construction of Kanellopoulos and Voudouris, Theorem 4.12, take a star with center $z$ and sites $q_0,q_1,q_2,q_3$ at distances $1,1+\varepsilon,1+2\varepsilon,1+3\varepsilon$ from $z$, where $0<\varepsilon<1/4$. For each permutation of the four sites add a point whose distances to the sites in the specified order are $4,4+1/4,4+2/4,4+3/4$. Connect each new point only to the sites by edges of the stated lengths and take shortest paths. No path through a new point shortens an old distance since traversing the point costs at least 8. A path from a new point using the wrong first site costs at least $4+2$ to reach the intended site. Thus all the prescribed distances hold. This is a finite metric realizing all strict site rankings. The original center and the four sites also induce strict rankings.

Any universally strategyproof mechanism of finite ratio has zero expected cost whenever one group is entirely at $q_0$ and the other entirely at some $q_k$, $1\le k\le3$. There are six such profiles, so almost every deterministic draw puts each group at its own site on all six. Fix any such draw.

For each group, hold all members of the other group at $q_0$. Restrict reports of the varying group to the strict domain. The site assigned to its facility defines a strategyproof one-site rule, since these agents approve only that facility. Its range contains $q_1,q_2,q_3$ by the six zero-cost requirements. At the all-$q_0$ profile, each rule picks the first site in its range by unanimity. The two choices must differ. Since the order at $q_0$ is $q_0,q_1,q_2,q_3$, exactly one range contains $q_0$. Call that group privileged for this draw.

For each agent $i$, use a test profile with $i$ at $z$, all other members of her group at $q_2$ and the opposite group at $q_0$. Every such test has cost at least 1 under any rule and has optimal cost at most $1+2\varepsilon$ by placing the two groups at $q_2$ and $q_0$ respectively. The two groups need different lower bounds.

* In the privileged group apply Lemma 4 with $x=q_0,y=q_2$. The center ranks $q_0$ first, and $q_2$ ranks itself first followed by $q_0$. Thus for at least one test of this group the group's facility takes $q_0$. Every other agent pays at least 2 by distinctness of the sites for the opposite group. Total cost is at least $1+2(n-1)$.
* In the other group, $q_0$ is outside the range. Use $x=q_1,y=q_2$. The rankings restricted to the range again meet Lemma 4. Thus for at least one test of this group its facility takes $q_1$. For a group of size $g$ the total cost in that test is at least $1+2(g-1)$.

To remove dependence on the privileged group, give each test in group 1 weight $a/(a^2+b^2)$ and each in group 2 weight $b/(a^2+b^2)$. The weights sum to one. If group 1 is privileged, weighted cost is at least

$$
1+2\frac{a(n-1)+b(b-1)}{a^2+b^2}
=3+2\frac{ab-n}{a^2+b^2}.
$$

The same lower bound holds with the groups reversed. It therefore holds after averaging over the deterministic draws. Any claimed factor $r$ must satisfy

$$
r(1+2\varepsilon)\ge 3+2\frac{ab-n}{a^2+b^2}.
$$

Let $\varepsilon$ decrease to zero and take $a=h,b=l$. This proves the lower bound in Theorem 1. $\square$

The result concerns expected **social cost** for given population size and unrestricted public approvals. The optimal **maximum individual cost** in general metrics and the optimal social cost on the line are different questions.

## Reference

Panagiotis Kanellopoulos and Alexandros A. Voudouris, *Truthful Two-Facility Location with Candidate Locations in Metric Spaces*, [arXiv:2610.18006v1](https://arxiv.org/abs/2610.18006v1), 13 October 2026. [DOI](https://doi.org/10.48550/arXiv.2610.18006). Definitions in §2, pp. 3–4. General-metric social cost in §4.2. Open problem in §5, p. 38.
