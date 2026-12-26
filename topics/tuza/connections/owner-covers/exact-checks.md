# Supplementary checks for maximum packing support

Use a shell with diff and Python 3.10 or later with assertions enabled. No Python packages beyond the standard library are needed. From this directory run

~~~sh
python3 -B exact-check.py | diff -u exact-check.log -
~~~

Expect no differences. The [script](exact-check.py) compares the following quantities using exact integers and rational numbers. See the [recorded counts](exact-check.log).

* For [the sparse pairing lemma](exact-probability.md#4-uniform-matching-edge-counts), compute the full distribution for each even size from 6 to 64 and every subset size at most one quarter of the size. In a pairing of $b$ elements with a distinguished subset of size $l$, first choose $2i$ elements of the subset to pair internally. Pair them, inject the remaining $l-2i$ subset elements into the complement, and pair the leftover complement. This counts pairings with exactly $i$ internal pairs. Compare the probabilities to both bounds, including the entire upper tail. For sizes through 14 enumerate all pairings separately and compare to the formula. This tests 285 distributions with 585,300 direct enumeration cases.
* For [the quadratic estimate](exact-support.md#6-completing-the-cover-estimate), use $q=12$, $C$ in $\lbrace 10,100,1000\rbrace$, all proportions in twelfths and nonnegative integer $R_1,R_2$ with sum at most $q$. The 3,549 comparisons check the lower bounds before and after completing the square.
* For [the packing and weight rules](exact-support.md#7-exact-packing-and-final-graph), form one block with its auxiliary triangles, a clique on the nine points of the affine plane over the three-element field and two pairing triangles at every clique vertex. Each clique vertex links to the two ends of a blue block edge and two new vertices. The pairing joins each of those ends to one new vertex. Across 64 choices of links the test reconstructs 9,728 triangles, checks edge-disjointness and the blue support of each packing, and checks every triangle's weight against the matching upper bound. It also reconstructs the contact graph.

These are local arithmetic and construction checks. The small graphs illustrate the weight certificate. They do not witness the asymptotic obstruction. The general existence and cover estimates use the written proofs.
