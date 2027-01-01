# Independent review of the cubic Newton step

Agent-assisted blind review, January 1, 2027. I recorded the mathematical and exposition review from the anonymous manuscript and primary sources before reading the Lean files.

## Verdict and scope

**Pass.** The example disproves the all-dimensions extension of (49) proposed by Rubbens, Bousselmi, Hendrickx and Glineur in [Remark 16, p. 32](https://arxiv.org/pdf/2506.22764v1#page=32). I checked the Hessian hypothesis in [(2), p. 1](https://arxiv.org/pdf/2506.22764v1#page=1), the global minimization rule (CNM), the coefficient in Theorem 7 and the additional hypothesis for (50) on [p. 30](https://arxiv.org/pdf/2506.22764v1#page=30). At $M=1$ the proposed right side is $(5/12)\lVert\nabla f(y)\rVert^{3/2}$. A single planar step suffices. The objective tends to $-\infty$ on the positive horizontal ray. The univariate theorem, the rate under a lower bound in (50), and optimality of any replacement constant are outside this disproof.

## Reconstruction

Differentiating (3) gives $\nabla f(0)=(-1/1000,0)$ and $\nabla^2 f(0)=\mathrm{diag}(-499/1000,0)$. The Hessian is affine. Its increment for displacement $(u,v)$ is the symmetric matrix with first row $((-3u+4v)/5,(4u+3v)/5)$ and trace zero. Squaring it gives $(u^2+v^2)I$, which proves the claimed operator norm in every direction.

For $r=\sqrt{u^2+v^2}$ the model is $-u/1000-499u^2/2000+r^3/6$. Subtracting the value at $(1,0)$ and multiplying by $6000$ gives

$$
3(u-1)^2+1500v^2+500(r-1)^2(2r+1).
$$

Since $r\ge 0$, equality requires both $u=1$ and $v=0$. This proves global uniqueness, including against the opposite step. Direct substitution in the objective and its first derivatives gives the decrease $701/2000$ and gradient $(-4/5,2/5)$. The target and the decrease are positive. Their fourth powers differ by $(5/12)^4(4/5)^3-(701/2000)^4=440529633119/1296000000000000>0$ in that order. I find no mathematical gap.

## Readability and references

A graduate reader can follow the argument independently. The manuscript explains what a line restriction loses, why the quadratic fixes the step, and how the mixed cubic changes the transverse derivative. The two short lemmas isolate the global checks. The calculation explains the rational constants and the use of fourth powers. I found no hidden deduction, notation conflict or unnecessary machinery. On p. 3 of the anonymous PDF the long theorem name runs off the right edge. I rebuilt the revised paragraph with Tectonic and inspected p. 3. The shorter sentences resolve the clipping and retain the correct scope.

[Bousselmi, Remark 10.47, printed p. 137](https://research.dial.uclouvain.be/server/api/core/bitstreams/3ede64bc-0372-44b1-aaf4-3dde6e873a5d/content#page=147) confirms the conjecture. I verified the [Nesterov–Polyak publication metadata](https://doi.org/10.1007/s10107-006-0706-8) and the Euclidean and spectral norms, (2.1) and the global step (2.4) in the [authors' 2003 version, pp. 4–5](https://webdoc.sub.gwdg.de/ebook/serien/e/CORE/dp2003-41.pdf#page=4). The publisher preview did not expose the 2006 equation pages. The step is directly checkable in (CNM) of the primary conjecture source.

## Lean source review

`CubicStep.Claim` in `NewtonClaim.lean` states a sufficient counterexample on the Euclidean plane for $M=1$. Its squared remainder bounds quantify over every base point and every positive tolerance. Taking nonnegative square roots gives the Fréchet derivative tests for the scalar objective and its gradient, with linear maps given by a dot product and a symmetric matrix. The Hessian test acts on every vector. The model uses the displacement, the correct factors $1/2$ and $1/6$, and the Euclidean radius. Strict comparison with every other point proves a unique global minimum. Cubing the nested square root of the squared gradient norm gives exactly the exponent in (49).

In `Resolution.lean`, `CubicStep.resolution` supplies the polynomial (3), its derivatives and the points $0,e$. I inspected `first`, `second`, `lipschitz`, `unique` and `violation`. Together they cover the full disproof. The existential statement does not prescribe the coefficients or endpoint values. These occur in the proof. The revised manuscript describes this distinction accurately. This was a source comparison only. Build, axiom audit and independent kernel replay require separate records.

## Independent arithmetic check

I ran `python3 check.py` and `python3 -O check.py` using Python 3.13.5. Both passed. The script differentiates the expanded polynomial and reconstructs (CNM) at zero. It verifies the Hessian and model identities on grids large enough to determine every polynomial coefficient by the univariate root bound in each variable. The endpoint comparison uses exact rational fourth powers and reproduces the positive margin above.
