# A counterexample at six edges

Let $L_n$ be the ordinary two-row ladder with $n$ columns. A piece is a connected set of one to $s$ edges. Each edge set counts separately, even when two sets use the same vertices. A packing is an unordered family of pairwise vertex-disjoint pieces. Write

$$
P_{s,n}(t)=\sum_{A\text{ a packing on }L_n} t^{|A|}.
$$

The empty packing contributes one. At most $n$ pieces fit, and all $n$ rungs together attain this bound. Let $H(s)$ say that for every $n\ge1$, the polynomial has $n$ simple negative roots, one in each gap between the roots of $P_{s,n+1}$.

**Proposition.** The classification

$$
\forall s\in\mathbb Z_{\ge1},\qquad H(s)\iff 1\le s\le6
$$

is false. In fact $P_{6,89}$ has a nonreal root.

## From packings to a two-vertex recurrence

The union of a packing determines it. A nonempty connected subset of the union lies in one piece, because edges sharing a vertex cannot lie in different pieces. Conversely a finite edge set decomposes into connected pieces by starting with singletons and merging any two meeting pieces until none meet. Each merge decreases the number of pieces, and the containment observation gives uniqueness in both directions. Thus one may sum over edge subsets, discarding a subset if any component has more than $s$ edges. Isolated vertices have no weight.

Process the first rung, then repeatedly add the two rails leading to a new column and finally its rung. At every step keep the two vertices at which unprocessed edges can still meet the processed region. A component missing both vertices has closed. Give it its factor $t$ immediately. The remaining information is either a split state $S(a,b)$ giving the edge counts incident through the two vertices in distinct components (zero means unused), or a joint state $J(k)$ for a single component meeting both vertices.

Start at $S(0,0)$. For each edge sum the two choices below. Discard any choice creating a component larger than $s$.

* An absent rung leaves the state unchanged. A present rung sends $S(a,b)$ to $J(a+b+1)$ and $J(k)$ to $J(k+1)$.
* For a rail replace the first vertex by a fresh vertex. A present rail sends $S(a,b)$ to $S(a+1,b)$ and $J(k)$ to $J(k+1)$. An absent rail sends $S(a,b)$ to $S(0,b)$, multiplying by $t$ if $a>0$. It sends $J(k)$ to $S(0,k)$ without a factor, since the second vertex keeps the component active.
* Exchange the roles of the two vertices for the other rail. After the last rung multiply by $t$ for each remaining distinct nonempty component.

These rules follow by merging exactly the endpoint components with the added edge, counting a shared component only once. Future additions cannot shrink a component. Each subset occurs along a unique sequence of choices and every component gets exactly one factor. This proves the recurrence, including the cap test.

## Exact sign certificate

Evaluate the recurrence backwards, starting with the final weights. At $x=-33/5$ store a common positive multiple of the triple $(f(x),f'(x),f''(x))$ for the polynomial of completions of each state. For terminal weights $1,t,t^2$ use scale $25$, hence triples

$$
(25,0,0),\quad(-165,25,0),\quad(1089,-330,50).
$$

At each rail increase the scale by five. The two possible weight operations on an incoming triple $(a,b,c)$ are respectively

$$
(5a,5b,5c),\qquad (-33a,5a-33b,10b-33c).
$$

The second formula is the product rule for multiplication by $t$. Sum triples for alternatives. Rungs require only addition. Apply 88 complete column steps and the initial rung at $S(0,0)$. For the resulting triple $(A,B,C)$ the integer check is

$$
B^2-AC<0.
$$

The accompanying file SixCalcRows.lean supplies the finite arithmetic certificate. Each of 22 successive tables is checked against four steps from its predecessor by kernel reduction, beginning with the terminal weights. The table has 49 split entries and seven joint entries including an unused zero index. SixCalc.lean proves agreement of the bounded table operations with the recurrence. Thus the checked integer is $25^{178}$ times the Laguerre expression at $x$.

For $D(f)=(f')^2-ff''$ the product rule gives $D(fg)=g^2D(f)+f^2D(g)$. Constants and real linear factors have nonnegative $D$ everywhere, so every polynomial splitting over the reals does too. The strict negative sign contradicts splitting. By the fundamental theorem of algebra there is a complex root with nonzero imaginary part. Hence $H(6)$ fails, contradicting the proposed equivalence already in its sufficiency direction. This argument does not determine the set of all valid caps.
