# The polynomial and its rate from a single scalar equation

ProgramComputer with OpenAI Codex, 26 December 2026. Use the [notation of the spatial reduction](../lean/spatial.md). For $n>0$ fix $0<u<1$, and put $c=(1+u)a$ and $d=(1-u)a$. Denote $C_j=(j+1)(j+2)/2$, $D_j=P_{j+1}'$,

$$
K_j(h)=\frac{D_j}{1-h C_j},\qquad T_j(h)=K_j(h)(1)=\frac{C_j}{1-h C_j}.
$$

For negative indices put both expressions equal to zero. The product functional $\mathcal M=(I-cE)\otimes(I-dE)$ differs from $L$ by a corner term $cd\thinspace E\otimes E$. At an optimizer the first variation kills the $L$ term. Thus the polynomial must represent corner evaluation in its parity class. This explains why the same one-dimensional kernels used for the odd auxiliary polynomial determine the first polynomial as well.

**Proposition 1.** The block rate is the unique $a>0$ with $cC_n<1$ satisfying

$$
cd\sum_{i=0}^{\lfloor n/2\rfloor} T_{n-2i}(c)\big(T_{2i}(d)-T_{2i-2}(d)\big)=1 .
$$

For that rate the optimizer with $q(1,1)=1$ is $q=cdR$, where

$$
R(x,y)=\sum_{i=0}^{\lfloor n/2\rfloor}
K_{n-2i}(c)(x)\big(K_{2i}(d)-K_{2i-2}(d)\big)(y).
$$

**Proof.** Take the rate and optimizer of [Proposition 3](../lean/spatial.md#3-the-first-equation). Then $0<d<c<1/C_n$. For $r+s\le n$ we have

$$
\mathcal M(qx^ry^s)=cd\thinspace E(x^{n+r})E(y^s).
$$

Here $L(qx^ry^s)=0$ and parity determines $q$ at all corners. We check the same identity for $cdR$. For $i\ge1$ the difference of the two kernels in $y$ pairs to zero when $s\le2i-1$, by [Lemma 2](../lean/spatial.md). Thus in every surviving term $r\le n-2i$. The kernel in $x$ gives the same endpoint moment in all these terms. The remaining sum telescopes in $y$, reproducing through $2\lfloor n/2\rfloor+1\ge n$. This proves the identity.

The difference $q-cdR$ has total degree at most $n$. Pairing with itself now gives zero. Strict positivity of $\mathcal M$ gives equality of the polynomials. Evaluation at the corner proves the scalar equation.

As $a$ increases before the first pole, both $T_{n-2i}(c)$ and the increment in the second factor are positive and nondecreasing. Indeed for $i>0$ the increment is

$$
\frac{4i+1}{(1-dC_{2i})(1-dC_{2i-2})}.
$$

For $i=0$ it is $1/(1-d)$. The prefactor $cd$ increases strictly. Thus the scalar solution is unique. See the [formal optimizer formula](../lean/QKernelTest.lean) and [rate characterization](../lean/QRateTest.lean).

For the [vertical sides](vertical.md), put $x=1$ and shift the index in the subtracted terms. Each weight then has just one kernel value in $y$ and a positive difference in $x$. This gives a convex combination because the normalization is at the corner.
