# Why every coloring admits a profitable deviation

[Theorem 1](paper.pdf#page=1) disproves universal existence. Each player gains precisely when its number of neighbors of the same color falls. Follow the argument in the [complete manuscript](paper.tex).

1. [Construct eight independent sets](paper.pdf#page=2). Three anchor groups impose costs on the five core groups using unit edges alone.
2. [Force the anchor colors](paper.pdf#page=3). Any departures from the assigned colors would give a coalition whose members all gain by changing to them.
3. [Exclude splits](paper.pdf#page=4). A four-player deviation forces groups $A,C$ to use distinct single colors. [Lean checks another coalition](paper.pdf#page=7) giving the same conclusion. With $A$ red, $C$ green and $Z$ blue, best responses force $E$ green, $D$ blue and $B$ red.
4. [Break the last pattern](paper.pdf#page=5). Move $A$ to green, $B$ to blue and $C,D$ to red. Leave all other players fixed. The four groups' individual conflict counts go from $(6,20,1,1)$ to $(5,19,0,0)$. Every mover gains, a contradiction.

[Corollary 5](paper.pdf#page=6) extends the construction on paper to each $k\ge3$.
