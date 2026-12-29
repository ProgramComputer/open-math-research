# Three tests for dominant actions

The [manuscript](paper.pdf) gives the full proof of Theorem 1. This guide connects its steps to the exact checks.

## A deviation at a random opponent profile

Fix a dominant profile $D$ and a feasible profile $O$. Let each opponent independently use her action in $D$ with probability $t$ and otherwise her action in $O$. Write $H(t)$ for the sum, over players, of their expected costs on their own $D$ action minus their expected costs on their own $O$ action against those opponents. Dominance gives $H(t)\le 0$ for $0\le t\le 1$.

A resource has $x,y$ users in the two profiles, with $z$ common users. Put $u=x-z$, $v=y-z$ and $d=x-y$. For a latency monomial $k^j$, its contribution to $H(t)$ is

$$
(1-t)p+tq-t(1-t)r,
$$

where $p=u(y+1)^j-vy^j$ and $q=ux^j-v(x+1)^j$. For $j=0,1$ we have $r=0$. For $j=2$ we have $r=d(d^2-3(u+v)+2)$.

Indeed the first two values are the endpoint differences. For a player using the resource only in $D$, the mean load upon using it is $y+1+(d-1)t$. For a player using it only in $O$, the mean is $y+(d+1)t$. When the relevant type is present, the variance is $(u+v-1)t(1-t)$ since all other switching users choose independently. Taking the square of each mean plus its variance gives the displayed quadratic coefficient after subtraction. The [independent checker](independent.py) recovers it by differentiating an expected sum of successive latency values.

## An integer inequality

Take $A=11393069$, $B=16552671$, $G=1431820$, $L=A+B$ and $N=12466934$. The weighted sum of the tests at $0,1,1/2$, with positive weights $A-2G,B-2G,4G$, contributes $Ap+Bq-Gr$ per monomial. The key inequality in Section 4 is

$$
L y^{j+1} - N x^{j+1} + Ap + Bq - Gr \ge 0.
$$

The proof treats every integer load and permits arbitrary overlap. In the hard quadratic range $x\ge y$ the slack increases with $z$, so setting $z=0$ suffices. The integer $w=4x-11y$ gives a short certificate because $w$ must agree with $y$ modulo four. Sections 3 and 4 explain the choice of constants and the four ranges for $w$. The [short checker](short.py) verifies those polynomial certificates. The [second decomposition](check.py) isolates a different finite region.

Multiply by nonnegative latency coefficients and sum. The weighted tests are nonpositive, so $N C(D)\le L C(O)$.

## A game where every deviation ties

Use the four types $(x,y,W)$ in Section 5. For each type distribute coefficient $W$ uniformly across all disjoint pairs of user sets of sizes $x,y$ on 326 players. Use only quadratic monomials. The two actions per player select the resources where she belongs to the first or the second user set. These weights give three cancellations, one for each of $p,q,r$. Therefore $H$ vanishes identically.

By symmetry, an individual's difference depends only on the number $k$ of opponents using the first action. Denote it by $h_k$. For $0<t<1$, divide the identity $H(t)=0$ by $326(1-t)^{325}$. This leaves

$$
\sum_{k=0}^{325}\binom{325}{k} h_k \left(\frac{t}{1-t}\right)^k = 0.
$$

The argument of this polynomial ranges over the positive reals. Each coefficient vanishes, so every $h_k=0$. Both actions are weakly dominant. The costs are $55891480$ and $24933868$. Their ratio is exactly $L/N$. The universal upper bound forces the second cost to be optimal.

The [Lean verification](verification.md) uses all player permutations to implement the uniform weights. It rescales both costs by the same factor. The manuscript also proves that 326 players are necessary and gives the strict-dominance limit.
