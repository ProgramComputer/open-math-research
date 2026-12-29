# A seven-channel obstruction to largest-belief scheduling

[Paper](paper.pdf) · [Lean statement](lean/ChannelClaim.lean) · [Integer certificate](certificate.txt)

Consider the conjecture following Proposition 3 in Hira, Ayesta, Righter and Verloop, [The value of preemption and observability in time-varying channels](https://doi.org/10.1017/S0269964826100382), §5.2, p. 11. Use their nonpreemptive model in §§3–4, with independent identical channels and an infinite backlog. Set

$$
K=7,\qquad p=q=999/1000,\qquad \mu=3/4 .
$$

Here $p$ is the ON to OFF probability, $q$ is the OFF to ON probability, and $\mu$ is the success probability conditional on an active ON channel. Thus $1-p-q=-998/1000<0$. Only successes and failures are observed. We give a stationary rule of strictly greater expected average throughput than largest-belief scheduling (LBS). The construction applies in particular from the post-completion histories in §5.2. It leaves the cases from three through six channels undecided.

The idea is to price each arrangement of the hidden channel states by its future value under LBS. Near deterministic alternation, choosing the second best channel can leave a better sequence of future choices. One exact improvement in this price suffices if the corresponding observable history recurs often enough.

## Ranking the channels

At the start of each slot record the vector $b$ of conditional ON probabilities in the order active channel first, then other channels in decreasing order of belief. The active channel can be chosen afresh immediately after success and must remain active after failure. At a fresh choice LBS picks the first channel in the fully sorted list. Reverse the idle order within ties and put the successful channel last. Equal beliefs give exchangeable bits, so other tie orders give the same belief and reward law. Given a history the hidden bits are independent, since the likelihood of an observation concerns only the active channel, and subsequent bit transitions are independent. Write

$$
L=1/1000,\quad U=999/1000,\quad T(x)=q+(1-p-q)x,\quad
r(b)=\mu b_1,\quad A(x)=T((1-\mu)x/(1-\mu x)).
$$

All beliefs lie in $[L,U]$ after one update. This includes all histories from earlier completions. A failure has probability $1-r(b)$, and the new vector is

$$
F(b)=(A(b_1),T(b_7),\ldots,T(b_2)).
$$

A success has probability $r(b)$. The fully sorted next vector is

$$
S(b)=(T(b_7),\ldots,T(b_2),L).
$$

Indeed the success certifies that the active channel was ON, so its updated probability is $1-p=L$. The unobserved probabilities reverse order because $T$ is decreasing. These updates are the formulas of §4.1, with a permutation of coordinates to express the policy. LBS has successor vectors $F(b),S(b)$.

## An exact price for LBS

Let $x\in\lbrace 0,1\rbrace ^7$ be the true bits in the recorded order, and put

$$
u_0(x)=(x_1,x_7,\ldots,x_2),\qquad
u_1(x)=(x_7,\ldots,x_2,x_1),\qquad
W(z,y)=999^{|\lbrace j:z_j\ne y_j\rbrace |}.
$$

Conditional on the bits and the outcome $i$, the next bits under LBS have probabilities $W(u_i(x),y)/1000^7$. No policy uses these hidden bits. This calculation only prices continuation under the known order update.

The file [certificate.txt](certificate.txt) contains the common positive denominator $c$, then a numerator $G$, then the 128 numerators $h_x$ in lexicographic order with the first coordinate most significant. Put $g=G/c$ and

$$
H(b)=c^{-1}\sum_x h_x\prod_{j:x_j=1} b_j\prod_{j:x_j=0}(1-b_j).
$$

For each $x$, with $D=1000^7$, the integer certificate satisfies

$$
4D(G+h_x)=3x_1Dc+
\sum_y ((4-3x_1)W(u_0(x),y)+3x_1 W(u_1(x),y))h_y.
$$

Also $0\le h_x<40c$, so $H$ is bounded. Averaging over the independent bits gives

$$
g+H(b)=r(b)+(1-r(b))H(F(b))+r(b)H(S(b)). \tag{1}
$$

Define $w_{k}=T^k(1)=(1+(-998/1000)^k)/2$, the belief $k$ slots after a success, and

$$
\beta=(w_{2},w_{4},w_{6},w_{8},w_{10},w_{12},w_{1}),\quad y_{\ast}=(w_{4},w_{2},w_{6},w_{8},w_{10},w_{12},w_{1}).
$$

The coordinates of $\beta$ strictly decrease. The same certificate gives

$$
1/15000 < \Delta:=H(y_{\ast})-H(\beta)<1/14000,\qquad
0.59482255<g<0.59482256. \tag{2}
$$

To verify the finite calculations, run Python 3.8 or newer with ordinary assertions enabled and execute `python3 check.py` beside the certificate. It checks all 128 identities, the bounds on every numerator, and the two inequalities using integer and rational arithmetic. Its seven binary transforms implement the matrix $W$ by applying the matrix with diagonal 1 and off-diagonal 999 in each coordinate. To evaluate $H$ the same transforms use first rows $(d-n,n)$ with $n/d=w_{k}$, retaining the all-zero output and dividing by the product of denominators and by $c$. Equivalently the identities and the sum for $H$ can be checked directly. The certificate was obtained by solving the displayed linear system with normalization $h_{0000000}=0$. Neither the method of solution nor uniqueness of that system enters the proof.

## A recurrent improvement

At a fresh choice, the competing policy takes the second largest channel precisely when the fully sorted vector equals $\beta$. Otherwise it takes the largest. On a failure it continues service. Thus it replaces $S(b)$ with $y_{\ast}$ just when $S(b)=\beta$. The tail remains sorted in this case. Call this replacement a trigger. The policy uses only the observable beliefs.

From every starting vector with entries in $[L,U]$ and a sorted tail, the 15-slot outcome word $(FS)^7 S$ guarantees a trigger. In fact a failure followed by a success gives

$$
S(F(b))=(T^2(b_2),\ldots,T^2(b_7),L).
$$

The first coordinate is strictly less than $T^2(1)=w_{2}$ since $T^2$ is strictly increasing and $b_2\le U<1$. Thus none of these pairs triggers a replacement. Seven such pairs flush all initial entries, leaving $(w_{13},w_{11},w_{9},w_{7},w_{5},w_{3},w_{1})$. The last success produces $\beta$. This also proves attainability under LBS from any post-completion history. At every step the conditional failure probability is at least $1/4$ and the success probability at least $3/4000$. Hence the word has conditional probability at least

$$
\delta=(1/4)^7(3/4000)^8>0.
$$

Let $J(b)$ now denote the mean number of slots until the next trigger, counting the triggering slot, under the competing policy. Conditioning at the ends of successive 15-slot blocks gives probability at most $(1-\delta)^m$ of waiting longer than $15m$ slots. Summing tails yields $1\le J(b)\le15/\delta$. Write $P$ for the one-slot expectation operator on the next vector under the competitor and $a(b)=r(b)\mathbf 1_{\lbrace S(b)=\beta\rbrace }$. First-step conditioning and (1) give

$$
J=1+PJ-a\thinspace J(y_{\ast}),\qquad r+PH=g+H+a\Delta.
$$

The first equation subtracts the continuation after a trigger because the waiting time stops there. Let $d=\Delta/J(y_{\ast})$. Subtraction cancels both trigger terms exactly, giving

$$
r+P(H-dJ)=g+d+(H-dJ).
$$

For either policy, any equation $r+PV=\lambda+V$ with bounded $V$ implies that the expected reward in $n$ slots is $n\lambda+V(b_0)-\mathbb E V(b_n)$, by conditioning and summing. Division by $n$ proves existence of the expected average and identifies it with $\lambda$. Equation (1) therefore gives average $g$ for LBS. The competitor has average $g+d$, strictly larger by at least $\delta/(15\cdot15000)$. This proves the claimed failure of average optimality. No claim of a practically large improvement, or of optimality of the alternative policy, is needed.
