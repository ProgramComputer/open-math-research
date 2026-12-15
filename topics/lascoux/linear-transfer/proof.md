# A coefficient order for products of linear forms

Let $F$ be any finite product of homogeneous linear forms with nonnegative real coefficients in variables $x_j$. Give each label one of three states, ordered low, free, high. Expand the product. On each monomial replace a power $x_j^m$ according to its state by

$$
1,\qquad 1+z+\cdots+z^m,\qquad z^m,
$$

respectively. Multiply these replacements across labels, retaining the original coefficient, and add over the expansion. Denote the resulting polynomial by $A_F(\sigma)$, where $\sigma$ lists the states. In particular $A_1=1$. Zero forms are allowed. The free replacement is performed on the **whole power**.

Extend any coefficient row by zero to all integer indices. For rows $a,b$ write $a\preceq b$ when

$$
a_s b_r\le a_r b_s\qquad(r\lt s).
$$

Identify polynomials with their coefficient rows, so $za$ shifts $a$ one place to the right.

**Theorem.** For every choice of states the row $a=A_F(\sigma)$ satisfies $a\preceq za$. It is log-concave with no internal zeros. For every additional nonnegative linear form $L$,

$$
A_F(\sigma)\preceq A_{LF}(\sigma)\preceq zA_F(\sigma).
$$

More generally, if the state of each label stays fixed or increases, giving $\sigma\le\tau$, then for any finite product $G$ of additional nonnegative linear forms,

$$
A_F(\sigma)\preceq A_{GF}(\tau).
$$

The claims also hold over any linearly ordered commutative semiring with zero least, positive products of positives, and the ordered semiring hypotheses in the [formal statement](lean/TransferStatement.lean). The real case uses the semiring of nonnegative reals.

## Order facts and zero rows

The relation is additive and closed under multiplication by nonnegative scalars in each argument separately. It is reflexive and invariant under a simultaneous shift. Every row is comparable in both directions to zero. If $a\preceq b\preceq c$ and $b$ has a positive entry, then $a\preceq c$. To prove this, suppose $a_s c_r\gt0$ for $r\lt s$. Choose $k$ with $b_k\gt0$. If $r\lt k$, the comparison with $c$ forces $b_r\gt0$. If $k\le r$, the comparison with $a$ first forces $b_s\gt0$ and then the comparison with $c$ forces $b_r\gt0$. Now $a_s b_r\gt0$ implies $b_s\gt0$. Multiply the two inequalities at $r,s$ and cancel $b_r b_s$.

A product has a nonzero transformed row either for every choice of states or for none. Indeed any positive term of the expansion produces a positive coefficient at some index in every state, and there is no cancellation. In the zero case all products with further factors also have zero rows.

## An induction with a common remainder

For a product $F$ and a chosen free label $j$, write $A$ for its row, and $A^-,A^+$ for the rows obtained by changing that label to low or high. We prove the stronger property that there is a nonnegative row $D$ such that

$$
A=A^++D=A^-+zD,\qquad D\preceq A^+,\qquad A^-\preceq zD. \tag{1}
$$

It implies $A^-\preceq A\preceq A^+$ by additivity. It also gives $A+zA^+=A^-+zA$. Transitivity gives $A^-\preceq A^+$ when the middle row is nonzero. If it is zero both endpoints vanish.

Induct on the number of factors plus the number of summands in their presentations, counting repeated terms. The two induction claims are (1) for every free label and $A\preceq zA$ for every state. For the empty product the unit row satisfies the shift inequality. Any missing label gives (1) with $D=0$.

**Insertion from the two claims.** Suppose the claims hold for $F$. With $A=A_F(\sigma)$, the transformed product after adjoining a single variable is $A$ or $zA$ for the two fixed states. For a free variable $x_j$, the geometric sum gives

$$
A_{x_j F}=A+zA^+=A^-+zA.
$$

When $A$ is nonzero, $A\preceq zA\preceq zA^+$ and $A^-\preceq A\preceq zA$ give the lower and upper bounds on this expression by additivity. The zero case holds directly. Summing with the coefficients of $L$ gives $A\preceq A_{LF}\preceq zA$.

**Shift inequality.** For a nonempty product $LF$, insertion for the smaller product $F$ gives

$$
A_{LF}\preceq zA_F\preceq zA_{LF}.
$$

Apply transitivity or the zero case. This proves the shift claim at the current size.

**One term of one factor.** For the remaining claim choose any occurrence of the free variable. Write the product as $(L+c x_j)F$. Denote the rows of $F$ by $P,P^-,P^+$ and those of $LF$ by $M,M^-,M^+$. Both products are smaller. Choose $D$ from (1) for $LF$. For the enlarged product the three rows are

$$
A=M+c(P+zP^+),\qquad A^-=M^-+cP^-,\qquad A^+=M^++czP^+.
$$

Consequently $A=A^++D'=A^-+zD'$ with $D'=D+cP$. The second equality uses $P+zP^+=P^-+zP$.

To see $D'\preceq A^+$, observe that $M^+\preceq A^+$ by $M^+\preceq zP^+$, and $P^+\preceq A^+$ by $P^+\preceq M^+$ and $P^+\preceq zP^+$. Hence

$$
D\preceq M^+\preceq A^+,\qquad P\preceq P^+\preceq A^+.
$$

For the other direction $A^-\preceq M^-$ follows from $P^-\preceq M^-$. Also $A^-\preceq zP^-$ by $M^-\preceq zP^-$ and $P^-\preceq zP^-$. Thus

$$
A^-\preceq M^-\preceq zD,\qquad A^-\preceq zP^-\preceq zP.
$$

In the first two chains a zero middle row forces the first row to vanish. In the last two it forces the last row to vanish. Here $D=0$ whenever one of $M^-,M^+$ vanishes, by state-independent vanishing and the first equality in (1). Additivity now gives both comparisons for $D'$, closing the induction.

## Consequences

Only finitely many labels appear. Raise the state of one label at a time, using (1) and transitivity, then insert the extra factors one at a time. If a zero row appears, the endpoint comparison is automatic by the zero-row observation. This proves the assertion for simultaneous changes.

Taking adjacent indices in $a\preceq za$ gives $a_{i-1}a_{i+1}\le a_i^2$. If $a_i,a_j\gt0$ and $i+1\lt j$, the inequality $a_j a_i\le a_{i+1}a_{j-1}$ forces $a_{i+1}\gt0$. Repetition fills the gap.

## Formal interpretation

The specification expands lists of weighted terms. A selected monomial is a word of labels. For each free label the binary contributions along its successive occurrences must be weakly increasing. With $m$ occurrences a string of total $q$ is uniquely $m-q$ zeros followed by $q$ ones, for $0\le q\le m$. The choices for different labels are independent. This is the geometric sum above. The formal recurrence allows a zero contribution leaving the label free, or a one contribution fixing its remaining copies high. The proof also verifies invariance under permutations of factors and summands. No assumption about a permutation specialization occurs in this theorem.
