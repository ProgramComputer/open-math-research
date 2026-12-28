# Four local swaps obstruct the linear weight test

Use the notation of the [weight test](potential.md). This example satisfies the original three rank equalities with triangle-free heads and independent active heads. No weight vector exists. The more general switch criterion still works.

Use four row heads $`a_i`$, four column heads $`b_i`$ and four private heads $`c_i`$. Indices are two-bit words, with addition by bitwise exclusive or. Use independent nonzero words $u,v$. The following are the twenty packed triangles, five per index.

$$
a_i b_i R_i,\quad a_i c_i S_i,\quad
a_i b_{i+u} T_{[i]_u},\quad
a_i b_{i+u+v} U_{[i]_v},\quad
a_{i+u} b_{i+u+v} V_i .
$$

Here $`[i]_h`$ denotes the pair of indices $i,i+h$. The tips of the same letter coincide only as specified by the subscripts, and all tips are exterior. Add the edges $`R_i S_i`$ and $`a_i V_i`$. For each of the four tips $Y$ of type $T$ or $U$, take a fresh exterior vertex $`Z_Y`$, include $`YZ_Y`$ in $M$ and add the two edges from $`Z_Y`$ to the two column heads at $Y$. These and the owner edges are all edges of $F$. Write $`K=(F-M)+xU_{\mathrm{heads}}`$ where the subscript distinguishes the head set from tips of type $U$.

**Ranks.** Each owner uses two packed legs. At $`V_i`$ an alternate $`a_i b_{i+u+v} V_i`$ in a packing of $F$ may be replaced by the native owner. The native row leg and base occur in no other old triangle, and the column leg was used by the alternate. Thereafter all triangles use two packed legs, except contacts on $M$. At most one such contact is used at each corresponding tip $Y$, and it occupies a column leg there. All other uses of legs at $Y$ pair a row with a column, so this leaves a distinct row leg unused. Counting forty packed legs gives $\nu(F)\le20$. The owners attain this also in $F-M$.

For $K$ there are four contacts, on $`R_i S_i`$, and every other triangle has one of the twenty bases. The [exact checker](grid.py) generates all triangles from the edges. For each subset of contacts it chooses at most one page per base, trying each disjoint possibility and the omission of the base. It prunes only when the number chosen plus all remaining bases cannot beat twenty. It finds no improvement. Hence $\nu(K)=20$.

**A second rank proof.** Here is a direct argument from the independently obtained form of the grid. Each triangle in $K$ belongs to one row $`a_i`$. Each row has five bases and one ordinary contact. To contribute six triangles it must use the contact and all five bases. In particular it must use $`xa_i c_i`$, which leaves no spoke for any other base of that row. The remaining triangles are then forced in order.

$$
a_i b_i T_{[i]_u},\quad a_i b_{i+u} U_{[i]_v},\quad
a_i b_{i+u+v} V_i,\quad a_i b_{i+v} V_{i+u}.
$$

Write $j=i+u$. The three bases in row $j$ at columns $j+u,j+u+v,j+v$ can now use only $`U_{[j]_v}`$ and $x$ between them. Indeed the corresponding column legs at $`T_{[j]_u},V_j,V_{j+u}`$ are already occupied by the excessive row. At most two of the three bases can occur. If row $j$ omits its contact it contributes at most four. If it uses its contact its private base at $`c_j`$ also needs $x$. At most two of those four bases can occur, so again the row contributes at most four. Pairing each row with its partner bounds the total by twenty.

**Infeasibility.** The four $`a_i b_i`$ are required and the four $`a_i b_{i+u+v}`$ are forbidden, by the free legs at $`V_i`$. At the two tips of type $T$, swapping the two columns replaces the native matching by the corresponding required pairs. At the two tips of type $U$, swapping the two columns replaces the native matching by the pairs native at the tips of type $T$. Summing the four optimality inequalities gives

$$
\sum_i w_{a_i b_i}\le\sum_i w_{a_i b_{i+u}}\le\sum_i w_{a_i b_{i+u+v}}.
$$

The left side is at least four and the right side at most minus four. This is a balanced combination of four local cycles as in §3 of the weight note.

**Switches still work.** Switch the required bases (including the private ones) and $`a_i b_{i+u}`$ at exactly the two indices $0,u+v$. Each pair at a tip of type $T$ now has just one retained owner. At each $U$ only one cross edge is switched. No other tip has two native owners, so the terminal graphs are acyclic. Thus Proposition 1 gives a cover. In fact all twenty bases and the eight contact labels already suffice. This obstructs just the weight condition.

## Exact checks

Run both commands from this directory with Python 3.10 or later and assertions enabled. Both comparisons should be silent.

~~~sh
python3 -B grid.py | diff -u grid.txt -
python3 -B grid-pairs.py | diff -u grid-pairs.txt -
~~~

The [first check](grid.py) uses $u=1,v=2$. The [second](grid-pairs.py) reconstructs all six ordered choices of independent nonzero words. It checks the local pair bounds by a separate enumeration. Both find 44 triangles in $F$ and 56 in $K$. The two constructions were found independently within the same project. The [replication](grid-crosscheck.md) supplies the direct row proof above. See the [independent review](grid-review.md).
