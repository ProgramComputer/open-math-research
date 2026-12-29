# Failure of Whittle indexability for a three-state source

**Counterexample.** The target is the multistate extension in Chen, Liew and Shao, [§VII.B, last paragraph, p. 16](https://arxiv.org/pdf/2102.06384v2#page=16), after their binary Theorem 2. See [Definition 1 and equations (15)–(18), pp. 5–6](https://arxiv.org/pdf/2102.06384v2#page=5). Write beliefs as rows, transposing the source's convention. With a known hidden transition matrix $P$, a passive slot takes $b$ to $bP$. An active slot reports the current state $i$ with probability $b_i$ and takes the belief to $e_iP$. The slot cost is $H(b)+\lambda u$ for action $u\in\lbrace 0,1\rbrace$. An arm is indexable only if the passive-optimal set for the infinite-horizon average cost expands as $\lambda$ increases. Ties favor passivity.

Take the strictly positive, nonsingular matrix and reachable belief

$$
P=\frac1{100}\begin{pmatrix}2&27&71\cr 88&2&10\cr 98&1&1\end{pmatrix},
\qquad
b_{\ast} = e_3P^3 = \frac1{10^6}(916838,22581,60581).
$$

For each cost the optimal action at $b_{\ast}$ is strictly passive at the lower price and strictly active at the higher one.

| Concave cost | Lower price | Higher price |
|---|---|---|
| $-\sum_i b_i\log_2 b_i$ | $29/50$ | $63/100$ |
| $1-\sum_i b_i^2$ | $43/200$ | $47/200$ |

The optimal number of slots until the next observation after seeing $i$ is $d_i$. At each lower price $d=(4,1,4)$ and at each higher price $d=(4,1,3)$. Observing earlier after state 3 reduces the probability that the next observation is state 2 from $0.24860369$ to $0.022581$. State 2 prompts immediate reobservation. The overall activation rate therefore can fall while this particular wait shortens.

## Exact finite certificate

For each row and price solve for $g$ and a column $h$ with $h_1=0$. Set

$$
F_k(b)=\lambda+\sum_{j=0}^{k-1}\bigl(H(bP^j)-g\bigr)+bP^{k-1}h,\qquad
F_{d_i}(e_iP)=h_i .
$$

This linear system is nonsingular. In the homogeneous system $d_i g+h_i=e_iP^{d_i}h$. Taking the maximum and minimum of $h$ forces $g=0$. Positivity at a maximum forces $h$ constant, hence zero.

Set $\delta=10^{-4}$. For each of the four systems the [rational checker](verify.py) verifies the following twelve inequalities.

$$
\begin{aligned}
F_k(e_iP)-h_i &>\delta &&(1\le k\le 4,\ k\ne d_i),\\
A(e_iP^4)&>\delta &&(1\le i\le3),\\
A(x)&=H(xP)-g+(xP-x)h .
\end{aligned}
$$

Use Python 3.10 or later. Run `python3 verify.py` with assertions enabled. It prints `PASS`. The checker encloses each logarithm by scaling its argument to $y\in[1,2]$, setting $u=(y-1)/(y+1)$, and bounding $\log y$ by the sum of $2u^k/k$ over odd $k$ from 1 to 19 with remainder between zero and $2u^{21}/(21(1-u^2))$. It divides by an enclosure for $\log 2$. All matrix and interval operations use rational arithmetic.

## Full belief space and average cost

The increment $F_{k+1}(b)-F_k(b)=A(bP^{k-1})$ exceeds $\delta$ whenever $bP^{k-1}$ lies in the convex hull of the rows of $P^4$, by concavity. This covers $k\ge5$ for arbitrary $b$ and $k\ge4$ for $b=e_iP$. Thus $V(b)=\min_{1\le k\le5}F_k(b)$ is a bounded continuous minimum over *all* positive waiting times, with $V(e_iP)=h_i$. Separating $k=1$ from $k>1$ gives

$$
g+V(b)=H(b)+\min\lbrace \lambda+bh,V(bP)\rbrace .
$$

The constant gain satisfies the first optimality equation too. Activation is strictly optimal on the hull of the rows of $P^4$, with gap at least $\delta$, since every later increment there is positive. This includes the stationary belief. Continuity gives the local constancy required in §IV.A, p. 6. At age $r\le d_i$ after seeing $i$, the unique optimal plan has $d_i-r+1$ slots left including the current slot. Indeed all plans from age $r$ have the same omitted prefix in $F_k(e_iP)$ for $k\ge r$. Every wrong action on this path has Bellman excess at least $\delta$.

For any causal policy, sum the nonnegative Bellman excesses. The expected cost through $T$ slots equals $Tg$ plus their expected sum plus a bounded endpoint term. The lower limiting expected average is at least $g$, and a stationary minimizing policy attains $g$ from every initial belief. The same statements hold almost surely because the omitted differences of realized and conditional next values are bounded martingale differences with vanishing time average.

## The action is forced even for stationary average-optimal policies

Suppose a stationary randomized policy uses the wrong action at $b_{\ast}$ with probability $q>0$. After the initial slot every coordinate of the belief is at least $1/100$. Consider any seven subsequent slots. If the first four are passive, the fourth belief lies in the hull of the rows of $P^4$ and incurs excess at least $\delta$. Otherwise the first activation during those four slots reports state 3 with conditional probability at least $1/100$. In the next three slots, activating at either of the first two ages already incurs excess at least $\delta$. Waiting through both reaches $b_{\ast}$, where the expected excess is at least $q\delta$. Each block therefore contributes expected excess at least $q\delta/100$. The lower limiting average cost is at least $g+q\delta/700$. A single exceptional action followed by optimal play need not change an average.

The argument works at every $e_iP^r$ for $1\le r\le d_i$ using eight slots. These beliefs form one closed recurrent class for every stationary optimum, since each observation can report any state. Other beliefs may be transient. In particular $b_{\ast}$ is recurrent at both prices. This rules out nested passive sets even after changing tie conventions. Taking two independent copies and one reliable channel gives the requested C-type system, since Definition 1 requires each arm to be indexable.

## Larger state spaces

For every $n>3$ append zero columns and repeat the first enlarged row for each extra state. Assign each extra state wait 4. All displayed inequalities hold at this boundary matrix by duplication. The original three equations still determine the gain and the first three biases. Each extra equation then determines one extra bias. The solution and all finite strict inequalities therefore persist on perturbing to nearby positive stochastic matrices, by continuity of the costs at zero. This gives open sets of examples at each dimension for both costs. The reversed belief moves with the matrix as $e_3P^3$.

## Second certificate for the formal disproof

Section 7 of the [paper](paper.pdf) treats the quadratic example with two potentials. The benchmark waits exactly at $e_iP^r$ for $1\le r<d_i$ and observes everywhere else. The age paths are disjoint. Invertibility would turn any coincidence between different ages into a positive power of $P$ with a unit row, contradicting positivity. All passive beliefs have first coordinate outside $(1/4,3/4)$, whereas the equilibrium coordinate is $2423/4916$. The benchmark observes within four slots and is constant near equilibrium.

If its next observation is in slot $s(b)$, put $J(b)=F_{s(b)}(b)$. The reset values are exactly $h_i$. Separating the first slot gives equality in the one-step cost comparison at gain $g$. Summing shows that the limiting expected average is $g$ from every initial belief.

Round each bias and the gain to ten decimal places. Add $10^{-4}$ to the third rounded bias and $10^{-9}+10^{-7}$ to the rounded gain, giving $\hat h,\hat g$. For each deterministic stationary rule taking the wrong action, let $L(b)$ be its first observation time capped at five. Set $W(b)=\hat F_{L(b)}(b)$ using the shifted data. Starting at the third reset row the wrong action excludes $L=d_3$, even allowing the rule to activate earlier. The exact row checks give $W(e_iP)\ge\hat h_i$. The shifted tail comparison gives $\hat F_6(b)\ge\hat F_5(b)$ by concavity. The one-step cost plus expected next potential is therefore at least $\hat g+W(b)$, even at the cap. Both potentials are bounded, so the rule has lower limiting expected average at least $\hat g>g$. This proves the [formal claim](lean/MonitorClaim.lean).
