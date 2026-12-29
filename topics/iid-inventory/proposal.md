# Two ordering intervals with iid demand

Gallego and Scheller-Wolf [§6, p. 613](https://doi.org/10.1016/S0377-2217(99)00314-8) describe the open single-interval problem for the model of §2. [Rossi, Chen and Tarim](https://doi.org/10.1016/j.ejor.2023.06.045) already give a counterexample for nonstationary demands. Here the same law applies independently in every period.

The proposed instance has three periods, capacity 3, setup fee 5, unit cost 1, holding rate 2, shortage rate 17, no discount and zero terminal value. Demand is 2 with probability $24/25$ and 9 with probability $1/25$. Stocks 1, 2 and 3 force respective first orders 3, 0 and 3.

## Checking the comparison

For integer orders the four columns are the optimum expected costs multiplied by 15,625.

| Stock | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 1 | 926650 | 718525 | 663275 | 641025 |
| 2 | 624775 | 647650 | 625400 | 633150 |
| 3 | 553900 | 609775 | 617525 | 553275 |

At each history place the order before demand and apply the two branch probabilities to the holding or shortage charge plus the remaining cost. The setup fee is payable only on positive orders. Minimizing over integer orders at each of the last two periods gives the table.

For real orders fix a policy tree and an integer starting stock. Round every pre-order and post-order level $s$ to $\lfloor s+u\rfloor$ with the same $u\in[0,1)$ at all histories. Integer demand commutes with rounding and each rounded order remains between 0 and 3. Average over the shift. Unit and stock costs are preserved because the rounding is unbiased and the penalty is linear on every interval between successive integers. Fees can only fall. At stocks 1 and 3 every first order below capacity rounds below capacity with positive probability. At stock 2 a positive order either stays positive at loss at least $1/25$ or incurs a fee of 5 that disappears on rounding. Hence the stated actions are strict even for real quantities.

Changing initial stock by $\delta$ changes a fixed plan's cost by at most $51|\delta|$. Every demand history sees the same stock change for three periods, with stage slopes bounded in magnitude by 17. The gaps against ordering at 2 and against inaction at 1 and 3 are at least $1/25$. Thus the decisions persist on the three open intervals of radius $1/2550$, as to whether the first order is positive. The full-order minus zero-order differences at 2 and 3 are $67/125$ and $-1/25$. This is a strict fall in the three-unit differences of the post-order function.

The [formal statement](lean/OrderClaim.lean) includes attainment at all starting stocks. The policy tree allows a distinct real order after each demand history.
