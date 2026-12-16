# When an exact turnpike misses the plant optimum

Consider Faulwasser and Pannocchia, [Industrial & Engineering Chemistry Research 58 (2019)](https://doi.org/10.1021/acs.iecr.9b00782), Conjecture 2, p. 13591. Problem (1) on p. 13584 defines the starred plant values by constrained minimization. Equation (25) identifies both the limiting output and the limiting applied input with those of this optimum upon convergence of Algorithm 2 for sufficiently large horizons.

**Theorem.** For each $a\ge 1$ there are three smooth scalar plants sharing a model, stage cost and constraints. For every even $N\ge 4$ and every filter gain $0\lt\sigma\le 1$, all five conditions of Conjecture 2 hold. From zero initialization the three runs agree in all controller variables, measurements and requested plant gradients. Each entire run is constant from time one onward. The common limiting input is the unique global minimizer on one plant, a strict local maximum on another, and a strict local minimum on the third. On each of the last two, both input and output miss their unique global optimal values and the steady cost gap exceeds $a$. The first and third plants agree even in their second derivatives at every queried input. For the third plant the input estimate and modifier are locally attracted to the suboptimal fixed point.

## Plant and prediction model

Use $x^+=u$ for both plant and model. Take $h(x)=x$ for the nominal output, $g(y,u)=-1$ and $\ell(y,u)=(u-1)^2+y-u$. Define $z=x(x-1)$ and take the true output $P(x)$ to be one of

$$
P_0(x)=x,\qquad
P_1(x)=x+z^2\left[a(z-3)-1/6\right],\qquad
P_2(x)=x+z^4\left[a(2z-5)-1/48\right].
$$

With $B_d=K_x=0$ and $C_d=K_d=1$, the steady state for any input is uniquely $x=u$, also in the augmented model. The plant map is $P(u)$ and the model map is $H(d,u)=u+d$. Both are everywhere smooth and single-valued, as are their Jacobians. These choices give conditions 1 and 3, including note e on p. 13597.

For (13)–(15) write $(w_-,d_-)$ for the prior prediction. The updates are $w=w_-$ and $d=d_-+y_p-w_--d_-$, with next prediction $(u,d)$. On nominal data with true state $x$ and constant offset $D$, the next prediction error is $(0,x-w_-)$ and the second is zero for arbitrary inputs. This observer is nominally asymptotically stable.

## Global solution at every horizon

Freeze any state estimate $w$, disturbance estimate $d$, modifier $m$, input estimate $v$ and terminal adjoint estimate $L$. The prediction has $x_0=w$, $x_{i+1}=u_i$ and $y_i=x_i+d+m(u_i-v)$. Substitute into (23), including the positive terminal term. For $N\ge 1$ the exact objective is

$$
w+N(d-mv)+\sum_{i=0}^{N-1}\left[(u_i-1)^2+mu_i\right]+(L-1)u_{N-1}.
$$

Indeed the sum of $x_i-u_i$ telescopes to $w-x_N$. Every control sequence is feasible. Put $c=1-m/2$. Completing squares gives

$$
u_i^\star=c\quad(i+1\lt N),\qquad u_{N-1}^\star=c+(1-L)/2.
$$

The excess cost of any sequence is exactly $\sum_i(u_i-u_i^\star)^2$. For $N=0$ only the initial state remains. This proves global optimality, uniqueness on the horizon and condition 5.

The terminal derivative is $\lambda_N=L$. For the stage Lagrangian $\ell(x+d+m(u-v),u)+\lambda_{i+1}u$, the derivatives in (6) are $1$ and $2(u-1)+m-1+\lambda_{i+1}$. Thus $\lambda_i=1$ at every stage and the displayed inputs satisfy stationarity. All constraint multipliers vanish. At a steady pair $x=u$, subtracting the steady cost at $c$ gives $(u-c)^2$. Hence $(c,c,1)$ is exactly the steady optimal state, input and adjoint. The pair is interior since the constraint holds strictly everywhere. Among stages $0,\ldots,N-1$ only the first and last can differ from this triple, for every optimizer and associated adjoint. This proves the turnpike count of p. 13585, including the adjoint as required by condition 4, uniformly in all five frozen parameters. Counting a terminal endpoint separately would add at most one.

## One record of observations

Initialize the plant, prior predictions, estimates and modifier to zero. At the sampled arguments $t=0,1$ all plants satisfy $P(t)=t$, $P'(t)=1$ and $P_2''(t)=P_0''(t)=0$. At time zero put $t=0$ and at every later time put $t=1$. We claim the true state, measured output and prior state prediction are $t$, the prior offset is zero, and

$$
(w,d,m,v,L)=(t,0,0,t,t).
$$

The measurement correction is zero. Since $N/2+1\lt N$, both the applied input and the midpoint input are exactly $1$. The midpoint adjoint is $1$. Thus (24) gives $v^+=L^+=1$, the plant moves to $1$ and the next prediction is $(1,0)$. The exact gradient in Algorithm 2 is $P'(v)=1$ at every step, verifying condition 2. Equation (18) gives

$$
m^+=(1-\sigma)m+\sigma\left(P'(v)-D_uH(d,v)\right)=0.
$$

This proves the claim by induction. We initialized the input and adjoint estimates used by (23) to zero, as in the manuscript version of Algorithm 2. The journal initialization line prints a bar on the input and a plain adjoint. The gradient step asks for the estimated input whereas (18) refers to the steady target. Sampling at the current steady input $c=1$ would give the very same derivative here.

Hence all variables, including the optimal prediction and both implicit steady targets, are constant from step one. Both limiting quantities in (25) are $1$.

## Comparison with the original plant problem

The true steady cost in (1) is $J_j(x)=(x-1)^2+P_j(x)-x$. For $P_0$ the unique minimizer is $1$. For $j=1,2$ expansion gives

$$
J_j(x)-J_j(2)=(x-2)^2\left[(x+1)^2 A_j(z)+1/3\right],
$$

$$
A_1(z)=a(z+1)-1/6,\qquad
A_2(z)=a(2z^3+3z^2+4z+4)-(z^2+4z+12)/48.
$$

Since $z\ge -1/4$, the first factor function is positive. For the second, write $2z^3+3z^2+4z+4=(2z+2)z^2+z^2+4z+4\gt 0$. Replacing $a$ by $1$ gives a lower bound on $A_2$ of $(2z+2)z^2+47z^2/48+47z/12+15/4$, which is positive on the same interval. The unique minimizing input is therefore $2$ on both alternatives. We have

$$
J_1(2)=1/3-4a,\qquad J_2(2)=2/3-16a,\qquad J_j(1)=0.
$$

At $2$ the optimal plant outputs are $1+J_j(2)$, distinct from $1$. Both losses exceed $a$. Factoring $(x-1)^2$ from each cost leaves a continuous function with value $5/6-3a\lt 0$ for the first alternative and $1$ for the second at $x=1$. This proves the asserted strict local extrema. The plants are fixed as the horizon increases through arbitrarily large even integers. Thus the implication in (25) fails. All three limiting points satisfy first-order stationarity.

## Attraction of the two feedback variables

Use the update of Algorithm 2 at the estimated input. For $P_2$ and any initialization, the horizon solution gives $v^+=1-m/2$. Since $P_2'(1)=1$ and $P_2''(1)=0$, choose $\varepsilon\gt0$ so that $|P_2'(v)-1|\le |v-1|/2$ when $|v-1|\le\varepsilon$. In this neighborhood, with $R=\max(|v-1|,|m|)$, we have

$$
|v^+-1|\le R/2,\qquad |m^+|\le(1-\sigma)R+\sigma R/2.
$$

Consequently $R_0\le\varepsilon$ implies $R_k\le (1-\sigma/2)^k\varepsilon$ at every step. This additional conclusion concerns those two coordinates of any valid trajectory, uniformly over the stated horizons. The counterexample itself starts from the prescribed zero initialization.
