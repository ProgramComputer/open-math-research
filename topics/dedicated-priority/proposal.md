# Three-server priority question

Proposed counterexample for [Saghafian and Veatch, §IV](https://doi.org/10.1109/TAC.2015.2454771). Label the exclusive classes A and B and the common class C. Give each an arrival rate of $1/10000$ and holding costs $1,1,3$, respectively. Use unit continuous discount. Servers A and B serve their own class at rates 4 and 6 or C at rate 1. Server C serves only C at rate $1/10$.

With one job of each class, serving C and B on the flexible servers beats giving A immediate priority. In the clearing model serving C on the first flexible server enables that server to take A after the shared job leaves. The third server is too slow to compensate. Compare all binary states with the clearing costs, adjusted below and above by small constants. Extend these functions off the cube by zero and a linear holding-cost bound, respectively. Bellman iteration and a uniform geometric bound on the lower error certify the gap on the full state space.

The source's normalized discrete-time objective is used throughout the formal argument. Review and verification pending.
