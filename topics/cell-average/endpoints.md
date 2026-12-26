# Local continuation of the sharp square at either endpoint

Agent-assisted proof for [#726](https://github.com/ProgramComputer/open-math-research/issues/726). A separate agent independently obtained an implicit-function argument. This version uses finite interpolation. No formal verification or novelty claim.

**Proposed theorem.** For each integer $k\ge1$ there is an $\epsilon_k>0$ such that both conjectures of [Cui, Ding and Wu, §3.7, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) hold for $\mathbb P^k$ whenever $1-\epsilon_k<|\theta|\le1$. The interval in this proof may depend on $k$.

Exchange the axes if needed, put $a=1+|\theta|$, $s=(1-|\theta|)/a$, $n=\lfloor k/2\rfloor$, and use the area and paired edge averages $C,X,Y$ of [the source](https://arxiv.org/pdf/2212.05045v1#page=16). Set

$$
\lambda_s=\max_{0\ne q\in\mathbb P^n}\frac{X(q^2)+sY(q^2)}{C(q^2)},\qquad
L_s=C-(X+sY)/\lambda_s.
$$

A positive formula for $L_s$ proves the inequality for every nonnegative polynomial. Its optimality follows by testing any maximizing square, which gives the source's sharp weight $1/(a\lambda_s)$.

**Small degrees.** If $n=0$, all three averages agree on affine polynomials, $\lambda_s=1+s$, the residual is zero and the constant square attains the bound. If $n=1$, the three Rayleigh eigenvalues on the orthogonal basis $1,x,y$ are $1+s,3+s,1+3s$. For $0\le s\le1$ the top is $3+s$, attained by $x$. Averaging coordinate signs reduces any polynomial of degree at most three to $A+Bx^2+Dy^2$. Its residual is

$$
\frac{2}{3+s}\left(A+\frac{1-s}{3}D\right).
$$

This is a positive weight times the average evaluation at $(0,\pm\sqrt{(1-s)/3})$. At $s=1$ the two points coincide, with the same positive total weight.

**Proof for $n\ge2$.** Write $c=(n+1)(n+2)/2$. The $n+2$ point Gauss–Lobatto rule in $x$ has $n$ distinct interior nodes $r_i$ with weights $w_i>0$ and normalized endpoint weights $1/(2c)$. The rule integrates through degree $2n+1$. Consequently

$$
(C-X/c)(p)=\sum_i w_i\int_{-1}^1 p(r_i,y) \frac{dy}{2}.
$$

For $p=q^2$, $q\in\mathbb P^n$, equality to zero forces $q(r_i,y)=0$ for every $i,y$, hence $q$ is a scalar multiple of $q_0=\prod_i(x-r_i)$. Thus $\lambda_0=c$ is simple. This is the endpoint construction in [Theorem 5.2, p. 24](https://arxiv.org/pdf/2212.05045v1#page=24) with the uniqueness in the square space made explicit.

For all sufficiently small $s\ge0$, the symmetric eigenproblem in the $C$ inner product has a continuous top eigenvector $q_s$ with coefficient of $x^n$ normalized to one. Indeed the largest eigenvalue varies continuously by compactness of the unit sphere. Any limit of normalized top eigenvectors as $s\to0$ is one of the two unit multiples of $q_0$, which precludes multiplicity nearby and gives the stated normalization. The eigen-equations read

$$
L_s(q_s h)=0\qquad(h\in\mathbb P^n).
$$

First work in degree $2n$. Division in $x$ by the monic $q_s$ gives $p=q_s h+R$, $\deg h\le n$, with $R$ spanned by

$$
\mathcal R=\lbrace x^i y^j:0\le i<n,\ i+j\le2n\rbrace .
$$

Every subtraction in long division preserves the total degree bound because $\deg q_s=n$. It therefore suffices to fit $L_s$ on $\mathcal R$ by a positive formula supported on zeros of $q_s$.

Use $2n+1$ distinct interior Gauss nodes $y_j$ with positive normalized weights $v_j$. At $s=0$, the product nodes $(r_i,y_j)$ with weights $w_i v_j$ give the residual exactly. Their evaluation matrix, with rows indexed by $\mathcal R$, has full row rank. A remainder vanishing at all nodes vanishes identically in $y$ at each $r_i$ by the $2n+1$ evaluations. It then vanishes in $x$ at every $y$ by the $n$ evaluations and $\deg_x R<n$.

At each fixed $y_j$, the $n$ simple roots of $q_0$ continue to $n$ distinct interior roots of $q_s(\cdot,y_j)$ for small $s$. Indeed one can choose disjoint closed intervals around the roots with opposite signs at their endpoints. The signs persist and degree $n$ forces exactly one root in each interval. There are only finitely many $j$, and these roots vary continuously. Move each node horizontally to its corresponding root. Keep all weights fixed except those in one nonsingular square minor of the original evaluation matrix. That minor remains invertible. Solve for the remaining weights to fit $L_s$ on $\mathcal R$. The solution is continuous and equals the strictly positive original weights at zero. Hence every weight stays positive for all sufficiently small $s$.

This gives the full residual by division. Average the formula over independent coordinate reflections. The averages preserve the residual and kill all monomials of odd total degree, hence the same formula integrates through $2n+1$. Since $s\to0$ as $|\theta|\to1$, this proves the theorem.

**An optional spacing identity.** Put $N=n+1$, $Q=P_N^{\prime}$ for the ordinary Legendre polynomial and $D_i=1-r_i^2$. The identity

$$
\sum_{j\ne i}\frac{1-r_j^2}{(r_i-r_j)^2}=\frac{N(N-2)}3
$$

controls interactions between moving roots. To see this, set $S_i=\sum_{j\ne i}1/(r_i-r_j)$ and $T_i=\sum_{j\ne i}1/(r_i-r_j)^2$. Factoring $Q$ gives $S_i=Q''(r_i)/(2Q'(r_i))$ and $T_i=S_i^2-Q'''(r_i)/(3Q'(r_i))$. Differentiate the Legendre equation once to obtain $(1-x^2)Q''-4xQ'+(N(N+1)-2)Q=0$. This and its derivative give $S_i=2r_i/D_i$ and $T_i=(N(N+1)-6)/(3D_i)-4r_i^2/D_i^2$. Expand $1-r_j^2=D_i+2r_i(r_i-r_j)-(r_i-r_j)^2$ to get $D_i T_i+2r_i S_i-(N-2)=N(N-2)/3$ as stated.
