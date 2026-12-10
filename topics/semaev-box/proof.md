# An exact determinant threshold for arbitrary selections of box shifts

## Statement

Fix $m\ge2$, $D\ge1$ and an integral polynomial $f$ in $m$ variables of degree at most $D$ in each variable, with coefficient one at $X_1^D\cdots X_m^D$. Set $C=Dm(m+1)$. Let $p,H>1$ be integers. Choose a finite column set $M\subseteq\mathbb N^m$ and depth $t\ge0$. Choose $|M|$ rows, allowing arbitrary offsets $u_s\in\mathbb N^m$ and powers $0\le k_s\le t$, subject to

$$
u_s+\lbrace 0,\ldots,Dk_s\rbrace^m\subseteq M.
$$

The matrix has entry

$$
L_{s,x}=p^{t-k_s}H^{|x|}[X^x]X^{u_s}f^{k_s},\qquad |x|=\sum_i x_i .
$$

**Theorem.** There exists such a choice with $0<|\det L|<p^{t|M|}$ if and only if $H^C<p^2$. The finite column sets may have holes. The upper corners of the rows need not be distinct.

This is the determinant comparison alone. The full box is budgeted even where the polynomial has zero coefficients. The theorem says nothing about finding unexpectedly short vectors, removing internal zero columns, or extracting algebraically independent equations.

## Counting lemma

Write $W=\sum_{x\in M}|x|$. Suppose $h(x)\ge0$ is integral, $Dh(x)\le x_i$ for every $i$, and every lattice point of the box from $x-Dh(x)\mathbf1$ to $x$ belongs to $M$. Then

$$
C\sum_{x\in M}h(x)\le 2W.
$$

Order the coordinates at $x$ by the pair $(x_i,i)$, with ties broken by index. For each $1\le a\le Dh(x)$ and each ordered pair $j\preceq k$ in this order, assign a slot $(y,k,b)$, where $y\in M$ and $1\le b\le y_k$.

* When $j=k$, set $y=x$ and $b=a$.
* When $j\prec k$, subtract $a$ from all coordinates up to and including $j$, keeping the others unchanged. Call the result $y$ and put $b=x_j$. The box condition gives $y\in M$. Since $k$ is unchanged and $x_k\ge x_j\ge a$, this slot exists.

To invert the assignment, take the coordinates with $y_i<b$. In the first case there are none. In the second they are exactly the lowered prefix, including any lowered coordinates tied at the boundary. Their largest pair $(y_i,i)$ identifies $j$. Thus $a=b-y_j$ and one recovers $x$ by raising that prefix. This proves injectivity. Counting the $m(m+1)/2$ pairs and the $W$ slots proves the inequality. The formalization numbers both the levels and the marks from zero.

## Arbitrary independent rows

Assume the determinant is nonzero. The unscaled polynomials are independent over the rationals, since a relation would persist on taking their columns. Let $h(x)$ be the largest feasible depth at $x$ up to $t$. For a fixed $1\le e\le t$, divide the rows with $k_s\ge e$ by the common factor $f^e$, omitting the scalar and variable scalings. The resulting polynomials remain independent, since multiplying any relation back gives a relation on the original rows.

Every monomial $X^v$ in such a quotient has $u_s\le v\le u_s+D(k_s-e)\mathbf1$ coordinatewise. The whole box from $v$ to $v+De\mathbf1$ therefore lies in $M$. Translation sends the possible quotient exponents injectively to points $x$ with $h(x)\ge e$. Dimension bounds the number of these rows by the number of those points. Summing over $e$ gives

$$
K=\sum_s k_s\le\sum_{x\in M}h(x),\qquad CK\le2W.
$$

The determinant factors as $p^{t|M|-K}H^W$ times a nonzero integer. If $p^2\le H^C$, then $p^{2K}\le H^{CK}\le H^{2W}$. Thus $|\det L|\ge p^{t|M|}$.

## Sharpness and attainment

Take $M=\lbrace 0,\ldots,DN-1\rbrace^m$ and $h(x)=\lfloor\min_i x_i/D\rfloor$. For each $x$ use power $h(x)$ and offset $x-Dh(x)\mathbf1$, with any common depth at least the largest power. The unscaled matrix has diagonal one. Every contributing column is at most its row corner coordinatewise, so ordering by total degree makes the matrix triangular. Its determinant is one.

Counting levels and reflecting all coordinates give

$$
K=D^m\sum_{j=0}^{N-1} j^m,\qquad
2W=m(DN-1)(DN)^m .
$$

The estimate $N^{m+1}\le(m+1)\sum_{j=1}^N j^m$ follows by telescoping $j^{m+1}-(j-1)^{m+1}\le(m+1)j^m$. In particular, $\sum_{j=0}^{N-1} j^m\ge N^m(N-m-1)/(m+1)$. Consequently, for $a,b\in\mathbb N$ with $aC<2b$, taking $N=2b(m+1)+1$ gives $aW<bK$ and $W>0$. Indeed $2b-aC\ge1$ and $2b(N-m-1)>aCN$. This also proves that the supremum of $K/W$ over all positive-weight fitting selections is $2/C$.

Suppose $H^C<p^2$. Put $A_0=H^C$ and $r=pA_0+1$. The binomial lower bound $(A_0+1)^r\ge A_0^r+rA_0^{r-1}>pA_0^r$ gives $H^{Cr}<p^{2r-1}$. Use $a=2r-1$ and $b=Cr$ in the construction. Then $H^{bW}<p^{aW}<p^{bK}$, hence $H^W<p^K$. This yields the required determinant.

## Semaev specialization

For the short Weierstrass equation with integer lifts $A,B$, start with $S_2(X,T)=X-T$. With $Y$ the eliminated variable use the quadratic

$$
Q(X,T,Y)=(X-T)^2Y^2-2((X+T)(XT+A)+2B)Y+(XT-A)^2-4B(X+T).
$$

At each step take the Sylvester resultant of the previous polynomial in $Y$ and $Q$. The first step gives the usual $S_3$. The new variable is prepended. Set the last argument $T=c$ after the recursion. This is the [Semaev recurrence](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=25) with a permutation of free variables.

For $m$ free variables the individual bound is $D=2^{m-1}$. The coefficient of the product of the free variables to power $D$ is the constant one before specialization. To see both assertions inductively, suppose the old bound is $d$. There are two old rows and $d$ quadratic rows. Each old free degree is at most $2d$, and both new degrees are at most $2d$. To reach $2d$ in every old free variable both old entries must contribute their full corners. By induction these have eliminated degree zero, fixing the last two columns for the old rows. The remaining rows have zero entries to the left of the diagonal, so only the diagonal remains. Its product is $(X-T)^{2d}$, with leading coefficient one. Moving the two old rows past the $d$ quadratic rows introduces no sign. The base case follows from $S_2$. The newest free variable and the retained argument are symmetric because the quadratic is symmetric in them. The monic corner therefore also gives the exact eliminated degree at the next step, even after reduction modulo a prime.

For [secp256k1](https://www.secg.org/sec2-v2.pdf#page=13) take $p=2^{256}-2^{32}-977$, $A=0$, $B=7$, and any target abscissa lift $c$. At $H^m\ge p$, one has $H^C\ge p^2$. The strict determinant comparison fails for every selection in this model. For example, at $m=2$ the strict condition is $H^{12}<p^2$, or $H^6<p$, whereas covering the usual factor-base scale requires $H^2\ge p$. The argument does not use the group order and makes no general security claim.
