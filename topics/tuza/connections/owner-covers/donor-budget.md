# The cost of the two-mark cut

Companion to the [geometry and random choices](donor-geometry.md). No formal verification. Use that note for all definitions and the two-mark theorem $\tau(G)\le 2k+m$.

## 1. The budget outside the units

Allow two purchases per chosen owner and three per other exceptional owner. The unit faces will get two purchases each. A slot carries $g_i$ uniform positions $H$, $z_i$ donor positions and $o_i$ ordinary positions, counting no fixed owners. Allocate $q=137/2000$ per ordinary position, and $q_s=86/1000$ for a donor in a slot of label size two or $q_s=79/1000$ for any other donor. The slightly larger donor allowance on pairs of slots is possible since their uniform owners have degree one.

* A chosen owner with no pair demands pays an expected $7/4$ before unit charges. Its two ordinary positions receive $2q<1/4$.
* A nonuniform owner pays $7/4$ before adjusting its $P$ split. Including the adjustment for two $Q$ splits gives $7/4+1/32$. The remaining $7/32$ splits into $7/64$ per donor position. From each such amount allocate $q_s$ to the slot and transfer the rest to its unique uniform neighbor on that label.
* Fixed owners pay only for the uncut positions and $H$, costing two in expectation. Their spoke is counted in a unit. Ignore any incoming transfers at these owners.
* Before omissions and cancellations, each other uniform owner pays two in expectation. A $Q$ omission saves one, and a $P$ cancellation does not change this cost outside the units. At a uniform owner with $f$ uniform and $l$ nonuniform neighbors we allocate $q$ to its $Q$ slot, leaving the following amount for its $H$ slot.

$$
B_s(f,l)=M_f(3/4)^l-q+l(7/64-q_s).
$$

Here $M_f$ and the cancellation probability $K_f2^{-l}$ are defined in [Section 2](donor-geometry.md#2-the-random-requests). The owner-level allowances now sum to at most the savings outside the units. It remains to pay the expected excess of unit purchases over two per face, including prepaid labels.

## 2. Why use different prepayment probabilities?

A prepaid label is particularly useful on a face with a single distinguished slot. Its opposite pair can cover the unit while the two other slots cost only their own requests. A face with three distinguished slots gets less benefit from the second or third prepayment. Randomizing which labels are prepaid allows us to balance these costs. Use the following independent probabilities for each label and set them to zero for nondistinguished slots.

| Label size $s$ | 2 | 3 | 4 | 5 | 6 | $\ge7$ |
| --- | --- | --- | --- | --- | --- | --- |
| $\rho_s$ | 0 | 0 | $3/8$ | $1/2$ | $1/2$ | 1 |

There is one simple case to set aside now. When $h=1$ and $s\ge7$, always buy the distinguished slot. The remaining two slots contain only ordinary requests. At such a slot, the excess of the probability of activity over the ordinary allowance satisfies

$$
1-(3/4)^o-qo\le 1-(3/4)^5-5q,
$$

since the consecutive differences $\tfrac14(3/4)^o-q$ change sign there. The two-purchase allowance leaves one after paying for the distinguished slot. Thus we have at least

$$
1-2(1-(3/4)^5-5q)=2043/12800>1/7
$$

for the share $1/s$ of the label. No late request requires any further purchase at that slot. This handles the face including any fixed owners.

## 3. Averaging over prepayments

For any other face use $F_i,S_i$ from [the request count](donor-geometry.md#3-face-charges-and-late-requests). Write $\rho_i=\rho_{s_i}$ and put

$$
a_i=1-\rho_i,\quad \eta=a_1a_2a_3,\quad
\beta_i=a_i+\rho_i F_i,\quad \gamma_i=a_i+\rho_i S_i.
$$

Thus $\eta$ is the probability of no prepayment here. The quantities $\beta_i,\gamma_i$ count a slot as inactive whenever it was not prepaid and otherwise test for no initial request or no stable request respectively. Independence of the three prepayment decisions gives the following local formulas.

**Initial charge.** Before cancellations and late requests, and apart from prepayment itself, the expected excess above two equals

$$
C=\eta\left(1-\sum_{i<j}F_i F_j+2F_1F_2F_3\right)
+(1-\eta)\left(1-\sum_iF_i\right)+\beta_1\beta_2\beta_3-\eta .
$$

This averages [the two charge formulas](uniform.md#4-charges-at-a-packed-face). In particular the expected product of the $F_i$ over the prepaid slots, restricted to a nonempty set of prepayments, is $\beta_1\beta_2\beta_3-\eta$. Both charge formulas are at most one, so $C\le1$.

**Cancellations.** For each slot $i$ let $b,c$ be the others. By [the cancellation rule](uniform.md#5-savings-from-cancellations) and [its strengthened prepaid credit](oriented.md#7-consequence-for-all-uniform-pairs-with-two-marks), the credit per $H$ occurrence is at least $D_i K_f 2^{-l}$, where

$$
D_i=2F_i\left[
\eta\left(F_b+F_c-2F_b F_c-\frac{g_b+g_c}{4}F_b F_c\right)+a_i-\eta\right]
+\rho_i F_i(2-\beta_b\beta_c-\gamma_b\gamma_c).
$$

Here $a_i-\eta$ accounts for a prepayment elsewhere on the face when slot $i$ was not prepaid. For a prepaid slot the other two products give the inactivity tests. In particular $D_i\ge0$.

**Late requests.** Use [the late request bound](donor-geometry.md#3-face-charges-and-late-requests), retaining only one third of the full rebate when more than one slot is prepaid. The mean cost per donor is at most

$$
A_i=\frac{S_i}{24}\left(1-\frac{\eta F_bF_c}{2}
-\frac{\rho_i}{3}(\beta_b\beta_c+2a_ba_c)\right).
$$

Indeed $\beta_b\beta_c$ tests for no initial request at any other prepaid slot, with $a_ba_c$ the part where there was no other prepayment at all. The latter event earns the full rebate.

**Common labels.** For a distinguished slot set $t=4/25$, $v_i=\min(2t,x_i)$ with $x_i$ from [the joint selection lemma](donor-geometry.md#4-joint-selections-at-arbitrary-distinguished-slots-of-one-label). Account for duplicate purchases and prepayment through

$$
R_i=a_i\left(2t v_i-t^2-v_i^2/s_i\right)-\rho_i/s_i .
$$

At an always-prepaid label only the last term is needed. For a nondistinguished slot put $R_i=0$. Summed over the slots of any label the last terms pay its expected cost. The other terms are covered by the expected savings at that label, since $v_i\le x_i$.

## 4. The finite inequality

By the preceding calculations, it suffices to prove at every remaining face that

$$
\sum_{i=1}^3\left(qo_i+z_i(q_{s_i}-A_i)+R_i+
\sum_{H\text{ at }i}\left(B_{s_i}(f,l)+D_i K_f2^{-l}\right)\right)\ge C .
$$

An inner sum runs over the occurrences, using their respective numbers $f,l$ of uniform and nonuniform neighbors. Terms for donors and uniform occurrences are absent at nondistinguished slots.

**Degree reduction.** By Lemma 1 of [the geometry note](donor-geometry.md#1-roles-and-geometry), we may bound $f+l$ by $d=s_i-1$ at $h=1$ or $d=\min(2,s_i-1)$ at $h\ge2$. For each $H$ use the minimum contribution over $f+l=d$. This is a lower bound because increasing $f$ at fixed $l$ decreases $M_f,K_f$ by their integral formulas. When $h=3$, at least one slot uses $d=1$ for all its $H$ occurrences. Add the smallest of the three nonnegative improvements from applying this restriction to a slot. It is zero if any slot has no $H$.

**Slot reduction.** Write $n_i=g_i+o_i+z_i$. It suffices to give each slot by the triple $(s_i,n_i,g_i)$, with $s_i=0$ when nondistinguished. Sizes at least seven reduce to seven, which has the highest cost among them and the same other terms since $h\ge2$. At $h\ge2$ size six reduces to five. The only changes increase the share of the prepayment and the quadratic penalty, so it suffices to check the smaller size. For a given triple the only effect of splitting $n_i-g_i$ into ordinary and donor positions is linear in the displayed inequality. Use the cheaper contribution for all these positions except that a distinguished slot with no $H$ needs at least one donor.

**Count bounds.** Since $0\le v_i\le2t$ and $s_i\ge2$ at a distinguished slot,

$$
R_i\ge-\rho_i/s_i-a_i t^2\ge-1/7 .
$$

Each uniform position contributes at least $1/20$, checked directly over the degree ranges above. Each donor contributes at least $q_{s_i}-S_i/24>0$, which exceeds $1/20$ when $n_i\ge2$. Thus a slot with $n_i\ge29$ alone supplies at least $29/20$ before subtracting at most $3/7$ across the three slots. This suffices since $C\le1$. More generally, at a distinguished slot use the lower bound

$$
g_i\min_{f+l=d}B_{s_i}(f,l)
+(n_i-g_i)\min(q,q_{s_i}-S_i/24)
-\rho_i/s_i-a_it^2 .
$$

At a nondistinguished slot use $qn_i$. No slot contributes less than $-1/7$, so skip any slot whose lower bound exceeds $1+2/7$. It remains to check unordered triples of slots with the correct count $h$ whose lower bounds sum to at most one.

**Exact check.** With Python 3.10 or later, run the [checker](donor-prices.py) from this directory with assertions enabled.

~~~sh
python3 -B donor-prices.py
~~~

Compare the four data rows to the [recorded output](donor-prices.log). All arithmetic is over scaled integers using $2^{140}\cdot 3^3\cdot 5^6\cdot 7$ as the unit. The code checks divisibility in every variable denominator calculation. It verifies 147, 8,425, 95,469 and 495,981 faces for $h=0,1,2,3$ respectively. The smallest margin for a face with a distinguished slot equals $27819/40960000$. The check verifies this finite local inequality only.

Summing the inequalities, including the separate case in Section 2, gives the desired expected total of at most

$$
2(k-r-m)+2r+3m=2k+m .
$$

The construction always covers every triangle, so some outcome achieves this bound. This proves the two-mark theorem. The hypothesis of two marks per chosen owner remains, as does the additive term for all other exceptional owners. Tuza's general conjecture remains open.
