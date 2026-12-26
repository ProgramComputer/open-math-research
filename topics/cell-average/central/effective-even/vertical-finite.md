# Finite vertical certificate

Exact certificate for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/README.md) passed. No Lean or Rocq coverage.

**Theorem.** Use the analytic bend (1) of [the horizontal proof](horizontal.md). For every even $n\ge4$, all $0<t\le1$ and all $|r|\le1$, $q(0,r)$ and $B_e(0,r)$ cannot vanish together.

The [vertical proof](vertical.md) covers all $n\ge512$. For smaller degrees, the [checker](vertical.cpp) subdivides the parameter and spatial intervals. Its two tests bound the same normalized kernel $U$ at any proposed common zero. The first test uses (3) of the vertical proof. The second uses the auxiliary equation to remove the derivative terms, as in (5) of that proof. The formulas (1), (3)–(5) of the vertical proof are identities already for $n\ge4$.

## 1. Boxes and tests

Use the same parameter arithmetic as [the horizontal checker](finite.md). The file includes the `Range` class and the secular bracket verification from [finite.cpp](finite.cpp). Check nonnegative intervals as there, including $0\le e<1$. The type `Band` permits signed intervals at the same scale $S=2^{43}$. Its products take the extrema of the four endpoint products and allow an extra unit at either end after division by $S$ towards zero.

Bisect $0\le r\le1$ on a dyadic mesh of step $1/2^{30}$. If a box cannot be certified, subdivide its $r$ interval first. Upon reaching mesh size split the $t$ interval and restart the spatial search in each child. Closed boxes share endpoints.

For the first test take $r\le1/2$. Evaluate (3) at the center of the spatial interval, directly with $D_{2j}$. The array `D` in `Data` is the coefficient interval of $D_{2j}$, including $1+b_0$ at zero and $\rho/\xi_m$ at the top. Include the top weight $w_m=\rho$. The cost of moving across a spatial radius $h$ is at most

$$
4h\sum_{j=1}^m (2j+2)w_j.
$$

Indeed for $Y=v^{3/2}E_j$, $\lambda_j=2j+3/2$, both $|Y|$ and $|Y'|/\lambda_j$ in angle are at most $\exp(3\tan\phi/(4\lambda_j))\le1.34$ by the integral equation of Lemma 4 of the horizontal proof and its derivative. Thus

$$
\left|\frac{d E_j}{dr}\right|\le
1.34 v^{-5/2}(\lambda_j+1.5\tan\phi)\le4(2j+2).
$$

Accept if this gives a strictly positive lower bound on $U$.

For the second test take $r\ge r_0>0$, where $r_0$ is the lower endpoint of the box. Using (5) write

$$
U(r)=G(r)-p P_N(r)/r,\qquad
G(r)=1+\beta F(r)+\sum_{j=1}^m R_j P_{2j}(r).
$$

Here $R_j$ is the bracket coefficient of $P_{2j}$ in (5). The intervals `f0` and `f2` are the constant and quadratic coefficients of $1+\beta F(r)$. The scalar $p=\beta d/\xi_m$ is evaluated as $\sum_{j=1}^m (-1)^j H_j d/(z-t C_j)$. Each ratio is at most 1, with equality for $j=m$. We need this identity only where (1) holds.

Evaluate the quadratic part of $G$ directly by interval arithmetic. For a positive lower bound $v_0$ on $v=\sqrt{1-r^2}$, the movement across radius $h$ in the sum of the Legendre terms costs at most

$$
h\min\left(\sum_{j=1}^m j(2j+1)|R_j|,\quad
\frac1{v_0}\sum_{j=1}^m 2j|R_j|\right).
$$

This uses $|P_k'|\le\min(k(k+1)/2,k/v)$, with the first bound also valid for $v=0$. Indeed the derivative expansion and $|P_j|\le1$ give the first estimate. The transition for $(P_k,v P_k'/k)$ first scales the second component by $k/(k+1)$ and then rotates, starting at $(r,v)$ for $k=1$. This proves the other estimate. Use the same derivative bounds for $P_N$ separately.

Accept if the lower bound $g$ for $G$ is positive and $r_0 g$ strictly exceeds the upper bound for $pP_N$. At any common zero this would give $U>0$, a contradiction.

## 2. Center calculations

As in [the horizontal checker](finite.md), compute the Legendre recurrence at scale $W=2^{58}$. Its rounding error in the value of $P_k$ at the center $r_c$ is at most $k/(W\sqrt{1-r_c^2})$. The integer square-root routine `sine_length` starts with a floating-point proposal and then compares integer squares to return a lower bound in units of $2^{-30}$. At the center that bound is positive. At an endpoint where this bound vanishes, only the derivative estimate valid at zero $v$ is used.

The columns of ordinary Legendre values are rounded towards zero at scale $2^{40}$. The columns of derivative values use their Legendre expansions with coefficient sum at most $M$, and are rounded towards zero at scale $V=2^{38}$. These are used only on the first test, where $1/\sqrt{1-r_c^2}\le2$. In each case add two units after rounding the recurrence error upwards. Multiply the resulting error by bounds on the absolute coefficient sum before testing strict inequalities. The code uses integer centers and computes all signed scalar products with 128-bit accumulators.

## 3. Reproduction

Use a C++17 compiler with signed 128-bit integers, signed overflow instrumentation and assertions enabled. Keep `finite.cpp` in the same directory. Run

```sh
clang++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -Wall -Wextra vertical.cpp -o /tmp/check-vertical
/tmp/check-vertical
```

The final line on 26 December 2026 was

```text
PASS n=4 through 510 even in 4633 intervals and 3705064 boxes. Visited 9896074 boxes.
```

The last count includes visited parent boxes. The 3,705,064 accepted boxes cover all required parameters.
