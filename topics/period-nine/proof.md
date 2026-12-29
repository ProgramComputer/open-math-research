# From a nine-step equality to a bound on every schedule

The [original question](https://doi.org/10.1017/S0269964811000039) asks whether WWRWRWRWR repeated forever is optimal. A period search cannot exclude a better long word or a schedule with no period. The [full proof](paper.pdf) constructs an upper bound one step at a time.

Let $x$ be the probability of good condition. The [two transition matrices](https://papers.tinbergen.nl/10036.pdf#page=13) give the next probabilities $f_W(x)=4x/5$ and $f_R(x)=7x/10+3/10$. The immediate expected rewards are $u_W(x)=x$ and $u_R(x)=0$.

Starting the word at $x=2401425/3598922$ restores this probability after nine steps. The mean reward there is $g=1854185/5398383$. Write $D=269919150$ and $G=Dg=92709250$. Solve for nine affine functions, one for each position of the word $w$, with indices modulo nine.

$$
h_i(x)=D u_{w_i}(x)-G+h_{i+1}(f_{w_i}(x)).
$$

The [construction](paper.pdf#page=2) fixes the additive constant by $h_0(0)=0$. The maximum of these nine functions still fails as an upper bound near both endpoints. Add two lines crossing the old ones at $2/5$ and $7/10$. Call the maximum of all eleven $H$.

The two [tables in Lemma 2](paper.pdf#page=3) specify the functions and verify the remaining thirteen pairs of an action and a next function. Each check compares one affine function with one or two others. Endpoints and the crossing of the latter suffice. For either action $a$ this proves

$$
D u_a(x)-G+H(f_a(x))\le H(x).
$$

All lines take values between $-D$ and $4D$. Summing cancels the intermediate potential values and gives an upper bound $Ng+5$ for the expected total over any $N$ actions. The nine equalities give a lower bound $Ng-5$ for the proposed schedule by the same cancellation. Dividing by $N$ proves optimality in the [liminf criterion](https://papers.tinbergen.nl/10036.pdf#page=8).

The [remaining argument](paper.pdf#page=4) uses the strict gap on the thirteen other pairs. Tracing the inequalities backwards, every ten-letter block absent from the cycle encounters a strict loss. Each loss can account for at most ten such blocks. In the other direction, cutting just after the first letter of each bad block leaves runs on the cycle or pieces shorter than ten. Each costs at most five in total relative to the optimal rate. This proves the zero-density criterion in Theorem 3. The strict gaps persist for small parameter changes by continuity on the compact probability interval.
