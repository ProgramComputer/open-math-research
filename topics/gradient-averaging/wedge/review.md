# Independent review of the run and three-gradient restrictions

Agent-assisted, nonblind mathematical review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. I read the proposed proofs after they were written. I took no part in developing the submitted arguments. The alternative ending below emerged during review. It has a separate status from the reviewed drafts. No Lean, Rocq or priority claim.

**Verdict.** The three proposed restrictions pass. I found no missing case or fatal inference. For any obstruction with arbitrary positive steps, each reduced optimal dual has a positive arc between runs ending before the final run. For steps in $[1,2]$, any obstruction must use at least four distinct gradients. The latter conclusion counts labels, regardless of how often a gradient repeats. Neither statement settles the unrestricted converse.

## Target and assumptions

I compared the drafts with the topic README, summary, history, and the variation, terminal, second-terminal, affine-output and review notes under `dual/`. The target is the actual unrestricted supremum of the objective gap at the fixed endpoint. The normalization uses a zero minimizer, value and gradient, Lipschitz constant at most one and starting norm at most one. Write $S=\sum h_i$, $B=1/[2(1+2S)]$ and $U=W(e_N)$. The obstruction under review is one maximizer above $B$ with $k\cdot(x_i-x_N)\ge0$ for every earlier site, where $k=g_N$. Unrestricted dimension matters in the separation and SDP arguments. No affine optimality, fixed rank, or upper bound by $B$ on every suffix-feasible trajectory is assumed.

The ordered interpolation slack is $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)$ with $y_i=x_i-g_i$, $u_i=f_i-\Vert g_i\Vert^2/2$ and $v_i=g_i\cdot y_i-u_i$. Equal gradients give equal $v$ by the two ordered slacks. Thus the score $g_j\cdot y_i-v_j$ depends only on the target gradient and the source lifted point. A positive finite arc ties two scores at its source. Source arcs from $\star$ require zero $v$.

The preceding dual results supply strict positivity of all $u_i$, no returns, a connected undirected support, rank at least two with zero in the gradient affine hull, $q_N=0$ and a positive terminal source. Choose a dual with no terminal outflow. At each earlier site with $h_i\ge1$, a positive incoming arc comes from an earlier site or $\star$. In particular site zero is a contact when $h_0\ge1$. The gradient span contains $x_0$ by start stationarity. I checked where each stronger step hypothesis enters. The arbitrary-step argument below needs neither initial contact nor the earlier-site property as an input.

The full scalar quadratic before restriction is

$$
U x_0^2-k^2/2+\sum_{i,j}\lambda_{ij}g_j(y_i-y_j).
$$

By balance, its last sum equals $-k y_N+\sum_{i,j\ \mathrm{finite}}\lambda_{ij}(g_j-g_i)y_i$. Upon identifying gradient variables the restriction remains positive semidefinite. Eliminating the start subtracts $D(\sum_i\psi_i g_i)^2/2$ from the restricted form evaluated at zero start, with $D=1/(2U)$. Each coordinate vector of actual gradients lies in its kernel. None of these kernel statements assumes that arbitrary scalar test vectors satisfy interpolation. If vectors are rescaled to set $k=(1,0)$, the trajectory has $f_N=U\Vert x_0\Vert^2$. The multiplier remains $U$.

## Checks of the arguments

**Run restriction.** If every inter-run arc ends in the last run, balance and connectedness force a positive injection at every earlier run. All its sites are contacts. The outgoing mean therefore ties its run gradient and $k$ at positive score, and every other gradient has at most that score. The derivative at $\delta_i$ is $\psi_i(2R_i\delta_i+R_i k-X_i)+H_iw_{i+1}$. At equality this gives $Y_i=R_i\delta_i+(H_i/\psi_i)w_{i+1}$. Pairing with $Y_i$ gives equation (4) and hence $q_i\psi_i>H_i$ once $D_i>0$. At nonfinal pivots the nonzero adjacent entry forbids zero diagonal. Direct elimination gives the displayed recursion, in which $R_{i+1}-R_i+H_i>0$ since $R_i<1+H_i$ and $R_{i+1}\ge1$. The final pivot may vanish. Backwards projection now gives either collinearity or one common transverse direction with strictly positive coefficients. Maximality at all the $Y_i$ forces all ratios $r_i$ equal. This gives a positive constant functional on all gradients and contradicts the affine-hull test. Splitting a run gives a **finer** partition. The same argument applies to those consecutive constant-gradient blocks.

**Three contacts.** Rank and affine hull force exactly three affinely independent labels in a plane through zero. All finite lifted sites have positive longitudinal coordinate by the segment condition for $h_i\ge1$ and terminal strictness. Thus the middle gradient in transverse order lies strictly above the chord and the two extreme gradients cannot tie. The two ordered slacks at consecutive sites give nonincreasing norms for $h_i\le2$. Different gradients of equal norm require step two and mutual ties. Retaining the new gradient at the next step would strictly favor the previous label. With no triple tie, three equal norms are impossible. A larger equal pair before $k$ cannot deliver the initial injection to $k$. These facts justify the initial run choice, also when the two smaller labels alternate.

For a first run interacting only with $C$, the derivative along $A$ and its inner product with $A-C$ give the stated first identity. The diagonal test then gives (2), including zero reverse flow in the equality case. **Clarify the strict sign after (3)** by writing $D w_1\cdot Y=\Vert Y\Vert^2+R A\cdot Y>0$ using $X=D(w_1+\alpha\delta)$. Thus $(D-p/\alpha)w_1\cdot Y=R C\cdot Y>0$ indeed forces $D\alpha>p$.

* With middle $k$, an earlier $k$ tying $A$ either has a later $k$ in the same run or already ties the other smaller label. Only the former can be a reverse arc. Terminal or later support then gives $(A-k)\cdot k\ge0$, excluded by (2) for a positive reverse mass. The transverse kernel and nonnegative diagonal force $\beta=0$, $D\alpha=2R$. Support then forces $b>1$. The balanced remaining pair gives diagonal $-2rt'$ and hence $t'=0$, contradicting $q(b-1)=0$ for $q>0$.
* With middle $A$, net flow to $k$ gives the required tie at the last $A$. Comparing slopes at that tie and any later $B'$ gives $(A-k)\cdot B'<0$. A positive tie slope contradicts this by $b<a$, and a nonpositive slope forces $a,b\ge1$, giving the benchmark by completion of the square.
* With middle $B'$, any reverse tie with $A$ would persist to the end of its run, where $B'$ ties $k$. This is impossible. Equation (3) then forces a positive $k$ coefficient of $A$ in the basis $B',k$, while comparison at a positive $B',k$ tie forces it negative.

**A noncontact label.** Initial and terminal contacts, the equal-norm switch rule, and $I_{NC}>0$ imply the stated exhaustive list of norm orders. For the last strict inequality, a hypothetical tie at $N$ would give $\sum_i\lambda_{iN}I_{iC}=0$ by $q_N=0$, impossible since $\lambda_{\star N}v_C>0$. This also simplifies two branches. On the final $k$ run a reverse tie $k\to C$ at $i<N$ gives

$$
0<I_{NC}=\left(\sum_{j=i}^{N-1}h_j\right)(b-1).
$$

Thus $b>1$ directly. The analogous comparison for $k\to A$ gives $a\ge1$.

* In the strict case the first noncontact site requires an earlier incoming arc. Any reverse $C\to A$ tie persists to the last $C$. For $w=0$, the positive row sum and kernel force $z<1$ and $J>H$. Hence no triple tie, $u=r=0$, $v>0$, then $s>0$. Terminal support gives $a\ge1>b$, so the positive transverse component of $Y'$ forces $D\alpha>p$ and the computed $V<0$. For $w>0$ the strict comparison above gives $b>1$, $a<1$, $s=0$ and excludes $v>0$ immediately by the tie difference at $Y'$ and $W$. With $v=0$, the negative $CA$ entry forces $J>0$ and the tie difference gives $a<0$. Only the first $k$ can send reverse mass, so $M_{Ck}>0$. The vector perpendicular to both kernel vectors has first and last entries of the same sign, an impossibility.
* With three equal norms, lifted values strictly decrease at switches because two antipodal labels cannot tie at positive score. The unique lifted point of a triple tie can therefore occur at only one switch of alternating pairs. The final pair excludes $C$, so the first pair contains it and starts at a contact. Counting displacements from that first switch gives $0<M_{CC}+\sum_{g_i=C}h_i=(M\mathbf1)_C$, incompatible with $(1,z,1)$ in the kernel and $z>1$.
* For a larger equal pair, the positive injection forces a triple tie. Its positive common score gives $\eta<\xi<1$ and makes the last alternating site the unique such tie. The mixed $Ck$ entry in the new coordinates forces reverse flow to $C$, hence $T\ge1$ and $b>1$. Only the first $k$ can send this flow. The reverse tie forces $t>0$ and the last alternating label to be $A$, so $m$ is positive and even. The original five Hessian identities, the positive sign of $t+\eta$, and the bounds leading to (4) check out. Specifically $s\ge t$ follows even if $Q=0$, and $p>q>0$ justifies division by $p^2-q^2$. When $z_0>2$ the second strict sign gives $w>A_0$, making the ratio comparison valid. The resulting bound contradicts $w>2s-t$ as claimed.

The submitted checker passes and its polynomial identities are consistent with these derivations. It tests the algebra conditional on its chosen restricted forms. In particular its alternating test starts after the parity and reverse-site reductions.

## Optional alternative ending for the larger equal pair

I derived this argument during review. It has not received a separate independent review. It replaces the calculation from “In particular $t+\eta>0$” to the end of that case. The preceding proof already supplies the reverse tie, $t\in(0,1]$, $a<1<b$, $m\ge2$ even and $T\ge1$. The notation below is local. The idea is to bound the starting norm by its projection along the triple tie. If the product of $C$ with the tie direction were too close to that of $A$, the two gradients could not have equal norms.

Let $p=(1-a)/H>0$, $u=(1,p)$ and $v=(-p,1)$. Write $Y=\ell u$ at the triple tie, with $\ell>0$. Set

$$
W=A\cdot v,\qquad K=-C\cdot v,\qquad \delta=C\cdot u-1=V/\ell>0.
$$

Here $A\cdot u=k\cdot u=1$. Terminal support at $y_N=Y-t A-(1+T)k$ gives $tW\ge(1+T)p$, since $(A-k)\cdot A=HW$. The suffix sign at the last $A$ gives $(1+t)a+T\ge0$. Substituting $a=(1-pW)/(1+p^2)$ yields

$$
\frac{1+t+T}{t}p^2\le [(1+t)W/p-T]p^2\le1+t+T.
$$

Hence $p^2\le t\le1$. Put $z=tW/p-2\ge0$. The reverse tie gives $(C-k)\cdot(tA+k)=0$. Taking coordinates along $u,v$ in this equality and in $\Vert A\Vert^2=\Vert C\Vert^2$ gives

$$
\frac{K}{p}=1+\frac{(1+t)\delta}{p^2(1+z)},\qquad
W^2=K^2+2\delta+\delta^2.
$$

In fact $\delta/p^2>1/4+z/2$. Otherwise put $d=1/4+z/2$. We would have $0<K/p\le1+2d/(1+z)\le(3+z)/2$ and

$$
(2+z)^2\le W^2/p^2\le ((3+z)/2)^2+2d+d^2.
$$

The left endpoint exceeds the right by $19/16+5z/4+z^2/2$.

The alternating visits give $X=Y+rA+m(A+C)$ and $S=r+2m+t+T$. In the dilated units $f_N=\ell-ta-T-1/2$. Write $D_{\star}=1+2S$. Expanding $\Vert X-D_{\star}u/(1+p^2)\Vert^2\ge0$ and using $u\cdot X=(1+p^2)\ell+r+2m+m\delta$ gives

$$
\Vert X\Vert^2-2D_{\star} f_N
\ge \frac{D_{\star}}{1+p^2}\left(2m\delta-2tpW+(1+2T)p^2\right)>0.
$$

Indeed the parenthesis exceeds $p^2[4(1/4+z/2)-2(2+z)+1+2T]=2(T-1)p^2\ge0$. This contradicts $U=f_N/\Vert X\Vert^2>B$.

## Independent checks

Use Python 3.10 or later with assertions enabled. I ran Python 3.13.5 with only the standard library. Run the first command in the submitted directory and the next two beside this report.

~~~sh
python3 -B check_rows.py
python3 -B check_review.py
python3 -B check_geometry.py
~~~

~~~text
PASS. Initial, strict, alternating and reduced polynomial identities.
First and strict rows 192
Larger pair and five-entry cases (192, 24)
Three equal norms 42
Block pivots 56
Geometries, benchmark checks, interpolable maximizers on tie line (790, 3160, 3160)
~~~

The independent matrix script balances individual sites by routing extra flow within labels. It evaluates the original quadratic on basis vectors and pair sums, then compares rows, parity-dependent mixed entries and Schur complements with the drafts. These tests check identities on arbitrary flows. They do not assume positive semidefiniteness or primal attainment.

The geometric search tests the alternative ending. It enumerates $A,C$ on the tenth grid in $[-4,4]^2$ with equal norms, $a<1<b$, $H>0$ and positive $\delta$. It solves for $t$ from the reverse tie and tests $T\in\lbrace1,3/2,2\rbrace$, $r\in\lbrace1,5/2\rbrace$ and $m\in\lbrace2,4\rbrace$. For each surviving case it maximizes $2D_{\star} f_N-\Vert X\Vert^2$ over the whole triple-tie line, verifies interpolation and signs at that maximum, and checks the strict bound. In all 3,160 trials these ties were feasible, and none exceeded the benchmark. These are maximizers of this one quadratic on a line only. No endpoint SDP optimality is asserted. The universal arguments are on paper.

Input SHA-256 digests before any integration edits follow.

~~~text
db432bc11e151bdd0aef30379b08e5c61bd373892f43726826085d953f54ac9f  three.md
c2582799e90c2441920a7f1b99a866304c8a79540a361fc21b5c990a1089bd19  noncontact.md
80484c1813e1a3f672de41f1f3a6800e1e5cfa149bc88369ab32bd04f1f05a67  block-star.md
64ed67e112c91e075396327a7891c469f8c287c223f433b49faf31d475c26837  check_rows.py
~~~
