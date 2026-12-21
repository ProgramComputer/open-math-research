# A network with unequal demands tied for worst cost

Three users have six units of traffic in total. The link latencies are

$$
f_1(x)=1+x,\qquad f_2(x)=2+x^2/5,\qquad f_3(x)=6+x.
$$

The user demands are unknown. An operator using this model wants a cost ceiling valid for every split. Each user can route to every link.

At loads $y=(3,3,0)$ the three average marginal costs $f_j(y_j)+(y_j/3)f'_j(y_j)$ are $5,5,6$. Thus the first two links are used at the same marginal cost and the last is inactive. The [theorem](proof.md) gives a sharp ceiling of

$$
3\cdot4+3\cdot19/5=117/5.
$$

For example a cost allowance of $24$ suffices for all demand splits under the model. An allowance of $23$ fails even for the split $(1/6,2,23/6)$.

On the active links the reciprocal slopes are $1$ and $5/6$. The greatest active price is $4$ and the inactive entry price is $6$. The equality interval from the theorem is

$$
[2+(11/6)(4-5),\ 2+(11/6)(6-5)]=[1/6,23/6].
$$

At the indicated unequal split the following rows give an equilibrium.

| Demand | Link 1 | Link 2 | Link 3 |
|---:|---:|---:|---:|
| $1/6$ | $0$ | $1/6$ | $0$ |
| $2$ | $1$ | $1$ | $0$ |
| $23/6$ | $2$ | $11/6$ | $0$ |

The smallest user ties the first link's marginal cost while sending it no flow. The largest user ties the third link's entry price. Both endpoints must be included. The rows also show why a test requiring all users to send positive flow on the same links would miss some maximizers.

## Exact finite check

Run `python3 -I example.py` here with Python 3.10 or later. The [script](example.py) uses rational arithmetic. For each split in units of $1/6$, it checks feasibility of the maximizing loads by solving the individual marginal equations for each possible set of positive flows. For a nonempty set $S$ and demand $d$ the necessary common marginal is

$$
\frac{d+\sum_{j\in S} f_j(y_j)/f'_j(y_j)}{\sum_{j\in S} 1/f'_j(y_j)}.
$$

All slopes in this example are positive, including on link 3. The script checks positivity on the proposed set and entry prices off it. It then tests whether the resulting rows sum by column to $y$. The interval test is compared only after this reconstruction.

Of 703 labeled splits, exactly 397 admit the maximizing loads and 306 do not. There were no disagreements. The computation tests the formulas in this example. The theorem covers continuous demands. No actual network or operational performance was measured.
