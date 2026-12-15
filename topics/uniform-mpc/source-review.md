# Scope audit of the uniform gain question

Agent-assisted source check, December 14, 2026. These derivations and examples are on paper. See the separate [Lean comparison](proof.md) for a different argument starting from the inequalities.

Johannes Köhler, Matthias A. Müller and Frank Allgöwer, [*Constrained nonlinear output regulation using model predictive control*, extended version v3, June 1, 2021](https://arxiv.org/abs/2005.12413v3), [Theorem 3, printed p. 21](https://arxiv.org/pdf/2005.12413v3#page=21) and [Remark 12, p. 22](https://arxiv.org/pdf/2005.12413v3#page=22). The [journal article](https://doi.org/10.1109/TAC.2021.3081080) is related. The [extended version, p. 1](https://arxiv.org/pdf/2005.12413v3#page=1) identifies Appendix B as additional material. Theorem 3 allows both the initial coefficient and the squared noise gain to depend on the horizon. The conjecture asks for a uniform gain as the horizon grows.

These earlier examples and the averaging proof are supplementary. The formal disproof uses the [scalar system](boundary.md) with signal set $[-1,0]$.

## Domain

[Section II-A, p. 2](https://arxiv.org/pdf/2005.12413v3#page=2) assumes a compact positively invariant exosystem set $\mathbb W$ and defines the regulator maps there. [Section II-B, p. 3](https://arxiv.org/pdf/2005.12413v3#page=3) sets $X=\mathbb R^{n_p}\times\mathbb W$, assumes compact $U$, and uses positive definite $Q,R$ in (4). [Appendix B, p. 20](https://arxiv.org/pdf/2005.12413v3#page=20) allows $\hat x_t\in\mathbb R^n$ in (36) and sets the initial condition in (38) to that estimate. Assumption 13 eliminates plant constraints. Assumption 15 gives (35) only on $\mathbb W^2$. No projection or invariance of $\hat w_t$ is specified.

Thus (38) has a minimizer for every estimate in $X$, by continuity, compactness of $U^N$, and invariance. Equations (36) and (37) do not ensure membership. On the original domains alone some solves may be undefined. If the data are extended arbitrarily, even globally Lipschitz continuations can preclude a uniform gain. The counterexample below tests this ambient interpretation. On trajectories with every solve in $X$, the uniform estimate follows.

## Constants on the stated domain

All Lipschitz constants below are uniform on their indicated domains. Write $p=x^p$, $q_+=\lambda_{\max}(Q)$ and likewise for $R$, using a minus subscript for the smallest eigenvalue. Positive upper bounds can always be enlarged.

1. By (2), (3) and Assumptions 13, 14, 17, the input $\pi_u(w_k)$ is admissible and gives $\sigma(x_k)\le(c_{s,u}/c_{s,l})\rho_s^k\sigma(x_0)$ by comparison with the exact regulator. The input penalty vanishes and the output cost is at most $q_+ L_h^2\sigma(x_k)$. Thus (8) holds globally on $X$ with $\gamma_s=1+q_+ L_h^2 c_{s,u}/[c_{s,l}(1-\rho_s)]$.

2. For [(9), p. 4](https://arxiv.org/pdf/2005.12413v3#page=4), use [(12), p. 5](https://arxiv.org/pdf/2005.12413v3#page=5) with the regulator as the comparison pair. Set $a=\min\lbrace r_-/c_{o,1},q_-/c_{o,2}\rbrace$, $W(x)=a V_o(p,\pi_x(w),w)$, $\gamma_o=a c_{o,u}$ and $\epsilon_o=(1-\rho_o)a c_{o,l}$. Then $0\le W\le\gamma_o\sigma$ and $W(f(x,u))-W(x)\le\ell(x,u)-\epsilon_o\sigma(x)$ on $X\times U$. The two positive terms in (12b) after scaling are bounded by the input and output penalties because $r_- I\preceq R$ and $q_- I\preceq Q$. This corrects the use of maximum eigenvalues in the printed proof of Proposition 3.

3. To prove (39), follow two trajectories $(p_k,w_k),(z_k,v_k)$ in $X$ with identical inputs. By (35), $\Vert w_k-v_k\Vert \le D\Vert w_0-v_0\Vert$ with $D=c_{u,w}/c_{l,w}$. Define $d_k=\sqrt{V_s(p_k,z_k,v_k)}$. Change only the first plant update from $w_k$ to $v_k$ and use (3a) at $v_k$. With $L$ the product of the Lipschitz constants of $\sqrt{V_s}$ in its first argument and $f^p$ in $w$, this gives $d_{k+1}\le\sqrt{\rho_s}d_k+LD\Vert w_0-v_0\Vert$. Hence $d_k$ is bounded by the maximum of $d_0$ and $LD\Vert w_0-v_0\Vert /(1-\sqrt{\rho_s})$. Equation (3b) gives (39) with

$$
c_{sw}=D^2+\frac{1}{c_{s,l}}\max\left\lbrace c_{s,u},\frac{L^2D^2}{(1-\sqrt{\rho_s})^2}\right\rbrace .
$$

The ambient quantifier in Lemma 2 needs more than (35) on $\mathbb W^2$.

4. Weighted Young's inequality applied to (4) and (7) gives (40a,b) with $c_\ell=q_+ L_h^2+r_+ L_{\pi_u}^2$ and $c_\sigma=1+L_{\pi_x}^2$. The latter follows by Cauchy–Schwarz on $\Vert p-z\Vert +L_{\pi_x}\Vert w-v\Vert$. These hold on $X$ and extend wherever those Lipschitz hypotheses hold.

5. Assumption 16 directly supplies (37a,b) along observer trajectories, with uniform constants and a possibly trajectory-dependent storage $E_t$. The list of constants omits $\gamma_5$ in (37c). The proof below avoids (37c). On $X$, (39) with one step and (37a,b) imply (37c) by splitting at the true next state, with $\gamma_4=2(c_{sw}+\rho)/\gamma_1$ and $\gamma_5=2\gamma_3/\gamma_1$.

## Alternative proof by averaging over a fixed prefix

Take $A=(\gamma_s+\gamma_o)/\epsilon_o$, $\theta=\min\lbrace 1,\epsilon_o/(12\gamma_s)\rbrace$ and an integer $m\ge\max\lbrace 1,32\gamma_s A/\epsilon_o\rbrace$. Set

$$
T=2\gamma_s A/m,\qquad B=c_{sw}\left((1+\theta)m c_\ell/\theta+2\gamma_s c_\sigma\right).
$$

For $x,z\in X$ and arbitrary $H,N\ge m+1$, let $u$ be the first action of any $N$-optimizer at $z$. Then

$$
\ell(x,u)+V_{H-1}(f(x,u))\le (1+\theta)V_N(z)+T\sigma(z)+B\Vert x-z\Vert ^2.
$$

Indeed, along that optimizer (9) telescopes to $\sum_{i=0}^{N-1}\sigma(z_i)\le A\sigma(z)$. Choose $1\le j\le m$ with $\sigma(z_j)\le A\sigma(z)/m$. Reuse the first $j$ controls from $x$. Equations (39) and (40a) bound their cost by $(1+\theta)V_N(z)+(1+\theta)m c_\ell c_{sw}\Vert x-z\Vert ^2/\theta$. Append a fresh $H-j$ tail using (8), (40b) at parameter one, and (39). Its cost is at most $T\sigma(z)+2\gamma_s c_\sigma c_{sw}\Vert x-z\Vert ^2$. This candidate forces only its first input in the displayed left side.

Fix a storage horizon $M=m+1$. At time $t$ set $x=x_t$ and let $z=z_t$ be the estimate passed to the optimizer. Apply the comparison with $H=M+1$, $N=N_t$ for the actual solve at $z$. Apply the reverse comparison with $x,z$ swapped and $H=N_t$, $N=M$, relaxing the forced first action to bound $V_{N_t}(z)$. This works even for varying horizons $N_t\ge m+1$. Combining with (9), (8) and (40b) at one gives for $Y=V_M+W$ along the true plant

$$
\Delta Y\le[-\epsilon_o+(2\theta+\theta^2)\gamma_s+(3+\theta)T]\sigma(x)+F\Vert x-z\Vert ^2,
\qquad F=(2+\theta)B+2Tc_\sigma.
$$

Each positive contribution inside brackets is at most $\epsilon_o/4$. If $\Vert x_t-z_t\Vert ^2\le b\Vert \hat e_t\Vert ^2$, summing and using nonnegativity gives the Theorem 3 estimate with

$$
J=\frac{1+2Fb/\epsilon_o}{(1-\rho)\gamma_1},\qquad
C=\max\lbrace 2A,J\gamma_2\rbrace ,\qquad G=J\gamma_3.
$$

Indeed (37a,b) imply $(1-\rho)\gamma_1\sum_{t=0}^K\Vert \hat e_t\Vert ^2\le\gamma_2\Vert \hat e_0\Vert ^2+\gamma_3\sum_{t=0}^K\Vert \eta_t\Vert ^2$. This uses the paper's observer error $\hat e_t=x_t-\hat x_t$.

For $z_t=\hat x_t\in X$ take $b=1$. Alternatively use a nearest point in $\mathbb W$ for the exosystem component only at each solve, leaving the raw observer unchanged. Compactness gives a minimizer and the triangle inequality gives $b=4$ even without convexity. This changes (38) and presumes the raw observer remains defined and satisfies (37a,b) for the resulting controls. Projecting inside the observer recursion needs a separate check.

## Test of arbitrary ambient continuation

Define $\mathbb W=U=[-1,1]$, $Z^p=\mathbb R\times U$, $c(w)=\max\lbrace -1,\min\lbrace w,1\rbrace \rbrace$, $Q=I_2$, $R=1$, and use globally defined maps

$$
s(w)=w+\max\lbrace w-1,0\rbrace ,\quad f^p(p,u,w)=p/2+u,\quad
h(p,u,w)=(p-w,2u-w),\quad
\pi_x(w)=c(w),\quad \pi_u(w)=c(w)/2.
$$

On $\mathbb W$, $s$ is the identity, (2) holds, and $|\pi_u|\le 1/2\lt 1$. Take $V_s=V_o=(p-z)^2$ with both comparison constants one in each case. With $\kappa=v$, (3) holds for $\rho_s=1/4$ without a locality restriction. Since $((p-z)/2+u-v)^2\le (p-z)^2/2+2(u-v)^2$, (12) holds with $\rho_o=1/2$, $c_{o,1}=2$ and $c_{o,2}=1$. Assumption 15 holds with $V_w(w,v)=|w-v|$ and both constants one on $\mathbb W$. Assumption 17 holds even globally. Lipschitz bounds for $f^p$ in $w$, $h$, $\pi_x$, $\pi_u$, and $\sqrt{V_s}$ in $p$ are respectively $0,\sqrt 7,1,1/2,1$, using the Frobenius norm for $h$.

In (36) take $L_{22}=-3/2$ with all other entries zero. Write $e_p=p-\hat p$, $e_w=w-\hat w$. A secant slope $d$ of $s$ lies in $[1,2]$, with any such choice allowed when $w=\hat w$. Then

$$
e_p^+=e_p/2,\qquad e_w^+=(d-3/2)e_w+(3/2)\eta_2.
$$

For $E=e_p^2+e_w^2$ this yields $E^+\le E/2+(9/2)\Vert \eta\Vert ^2$. The observer correction squared is $(9/4)(-e_w+\eta_2)^2\le(9/2)(E+\Vert \eta\Vert ^2)$. Thus (37) holds for all trajectories with $\gamma_1=\gamma_2=1$, $\rho=1/2$ and $\gamma_3=\gamma_4=\gamma_5=9/2$. These constants are independent of the horizon.

Start true and estimated states at $(1,1)$. The constant input $1/2$ has zero total predicted cost, so $u_0=1/2$ for every minimizer. For $N\ge2$ take $\eta_0=(0,-2/(N-1))$ and all later noise zero. At time one the true state is $(1,1)$ and the estimate is $(1,1+\delta)$ with $\delta=3/(N-1)$. Thus the estimate immediately leaves $X$. Equation (38) with the given ambient continuation still has an optimizer at every finite step.

For any controls $v_0,\ldots,v_{N-1}$ at this solve, $p_0=1$, $p_{k+1}=p_k/2+v_k$, $p_k\le2$, and $w_k=1+2^k\delta$ in the prediction. Holding the tail fixed, $\partial p_k/\partial v_0=2^{1-k}$ for $k\ge1$. The half derivative of the predicted cost in $v_0$ is

$$
v_0-1/2+2(2v_0-1-\delta)+
\sum_{k=1}^{N-1}2^{1-k}(p_k-1-2^k\delta)
\le 1/2+2+2-2(N-1)\delta=-3/2.
$$

It follows that $u_1=1$ for every optimizer. The true plant at time two is $3/2$, so $\sigma(x_2)=1/4$. The initial term is zero and the noise energy is $4/(N-1)^2$. Even $K=2$ forces $G\ge (N-1)^2/16$. This rules out a uniform gain if the hypotheses require (2), (35) only on $\mathbb W$ while allowing arbitrary ambient continuation in (36), (38).

This example violates the ambient conclusion of Lemma 2 since starting exosystem states $1$ and $1+\delta$ separate by $2^k\delta$. Likewise (8) cannot hold at $(1,1+\delta)$, where $\sigma=0$ while the first output costs at least $\delta^2$. It does not refute a theorem taking the ambient inequalities as additional hypotheses, nor the in-domain result above. The regulator equations themselves do not extend globally in this example.

### Independent scalar-output variation

Keep the same sets, dynamics and regulator, use $h=p-w$, $Q=R=1$ and $L=(0,-3/2)^\top$. The same checks give (2), (3), (12), (35) on their required domains. Here $e_w^+=(d-3/2)e_w+(3/2)(e_p+\eta)$. With $E=36e_p^2+e_w^2$,

$$
E^+\le9e_p^2+e_w^2/2+9(e_p^2+\eta^2)=E/2+9\eta^2.
$$

The correction squared is bounded by $(27/4)(E+\eta^2)$. Thus (37) holds with $\gamma_1=1$, $\gamma_2=36$, $\gamma_3=9$, $\gamma_4=\gamma_5=27/4$, $\rho=1/2$. Choose $\eta_0=-1/(N-1)$ so $\delta=3/[2(N-1)]$. Omitting the second output term from the half derivative gives the bound $1/2+2-3=-1/2$. The same argument forces $G\ge (N-1)^2/4$.

### Independent obstruction to ambient (9)

Even globally stable exosystem dynamics would not force (9) everywhere without a suitable extension of (2). In the two-output example replace $s(w)$ by $w$ everywhere, and $\pi_u(w)$ by $\max\lbrace -3/2,\min\lbrace w,3/2\rbrace \rbrace /2$. The assumptions still hold, including the same observer inequalities with $d=1$. The ambient state $(p,w)=(3/2,3/2)$ with $u=3/4$ is fixed, with cost zero and $\sigma=1/4$. No storage can satisfy (9b) there for any $\epsilon_o\gt 0$. This separate observation concerns the domain of (9) only.
