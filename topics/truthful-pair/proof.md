# Proof guide

The [paper](paper.pdf) gives the full proof. The key is to charge for the disruption caused by assigning one site first while accounting for the savings enjoyed by the deciding agents themselves.

## Construction, Sections 2–4

Let $a,b,c$ count approval of the first facility alone, the second alone and both. In the first serial rule a uniform first-only agent chooses her nearest site. An independently sampled approver of the second then chooses among the remaining sites. The second rule interchanges labels. A third rule lets a uniform double approver select both sites and randomizes the labels fairly. Fix the choices of representatives, label order and tie orders in advance. Each representative then minimizes her own cost over a menu independent of her own report.

For $c=0$ and $ab>0$, put probability $(a^2-a+b)/(a^2+b^2)$ on the first rule and the remaining probability on the second. Equalizing the two cost coefficients gives the ratio

$$
3+2\frac{ab-n}{a^2+b^2}.
$$

This is largest at a balanced split. For $c>0$ and $n\ge3$, use weights $4a(a+2c)$, $4b(b+2c)$ and $3c(n+4c+4)$, omitting zero weights and normalizing. The four inequalities in Section 4 bound the coefficients of the four approval costs separately. Section 3 handles a single approved facility and the small mixed case.

## Obstruction, Sections 5–6

On a four-site star, supply 24 extra reports realizing every strict order. Hold one group at the shortest leaf $q_0$. A finite guarantee at zero optimum forces the varying group's rule to have all three other sites in its range for every positive-probability draw. At the common profile exactly one group can also obtain $q_0$.

Test each agent at the center with her group mates at $q_2$ and the opposite group at $q_0$. A voting lemma on the actual range forces at least one costly test per group. Give each test mass proportional to its group size. This balances the two possible groups with access to $q_0$, independently of the draw. The weighted cost is at least the displayed ratio, while each optimum tends to one as the four radii tend to one. A balanced split matches the upper bound.
