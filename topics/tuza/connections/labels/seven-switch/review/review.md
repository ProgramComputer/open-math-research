# Independent review of the seven-owner calculation

24 December 2026. Agent-assisted mathematical and computational review. **Pass for the two stated bounds.** No Lean or Rocq check. This is a partial result for Tuza's conjecture.

For seven edge-disjoint triangles whose union has a unique triangle decomposition, any one prescription per owner leaves cover cost $b\le 4$. Suppose every non-owner triangle in this union, including those already hit, has at least two marked edges. If at most two owners are fixed and the rest may independently keep their prescription or switch to any marked edge in their own triangle, one switch suffices for $b\le 3$ when needed. The extension below allows **three** fixed owners and at most two switches.

I checked how uniqueness is used. In the proposed substitution, the two tips are distinct by the distinct-tip lemma. The two replacement pages are therefore edge-disjoint. Each group of at most two spokes through one terminal can be freed separately, since different terminals are joined by edges of original type 3 owners. Using the old units keeps the other replacement triangles intact. I take the underlying local and marking lemmas as inputs.

## Enumeration

I inspected [gen.cpp](../gen.cpp) and the cost and switch tests in [screen.py](../screen.py). Incidence blocks of size at least two cannot repeat. Private vertices complete each owner and cannot occur in a demand. At most one demand arises per triple of owners, so 35 demand bits suffice. Deleting hit demands cannot increase cost. The exact partition search requires a changed triangle. The orbit expansion uses every owner permutation.

I separately wrote [verify.py](verify.py). It appends each owner at zero to three old vertices with pairwise disjoint incidence masks and uses new vertices elsewhere. Deleting the last owner proves completeness by induction. Sorting owners by vertex multiplicities and trying every permutation within ties yields one canonical representative. The count of permutations attaining its minimum gives the stabilizer order. A second decomposition exists precisely when some nonempty edge-disjoint collection of demands fills whole owners, by removing common triangles. I computed all unions of up to three purchase effects, then checked the cost-four cases by two pairs of purchases.

Of 1,865 orbits with 5,593,833 labeled systems, 4,552,833 systems pass before prescriptions, 188,190 of the remainder have a second decomposition and 675,150 more pass for all prescriptions at cost three. The last 177,660 systems form 45 orbits. Their representatives have 328 prescriptions of cost four and none higher.

For each such prescription, call an edge good if switching to it gives cost at most three. Join two owners if their good edges occur in one demand. Unless the fixed owners cover this graph, some demand has two good edges in free owners. At least one of those edges is marked. The minimum vertex cover sizes 3, 4 and 5 occur 2, 271 and 55 times. This proves the assertion for at most two fixed owners.

## Extension to three fixed owners

The only remaining pairs of prescription and fixed set are in row 22, counting from zero. The owners in order are $036,047,012,134,235,458,678$. Their demands are $013,014,023,034,067,123,345,478$. Digits denote vertices. The fixed sets use owner indices starting at zero.

| Prescription | Fixed indices | Second switch options | Additional cover |
|---|---|---|---|
| $36,04,12,13,25,58,68$ | $0,4,5$ | $01$ or $14$ | $03,34,47$ |
| $36,47,12,13,25,58,68$ | $0,3,4$ | $48$ or $78$ | $03,04,34$ |

If $67$ is marked, switch $68$ to $67$ alone. Otherwise $067$ forces $07$ to be marked. Switch owner $047$ to $07$. In the first row demand $014$ ensures one second switch option is marked. In the second row use $478$. Make that switch in its free owner. The displayed cover works in each row both for the single switch and for either double switch, by the demand list.

For the pair application, the fixed prescriptions must suffice to meet all pair demands. After changing prescriptions, recompute the unit requests. With seven chosen owners at least one unit still has odd request count. Substituting $b\le4$ in the rounding bound gives $\tau\le 2k+m$ and $b\le3$ gives $\tau\le 2k+m-1$. Switching inside one component of a larger residual graph could revive crossing demands. The switch argument alone does not justify that use.

## Reproduction

I used Apple Clang 21.0.0 and Python 3.13.5 with assertions enabled. From this directory run the following with a C++17 compiler and Python 3.10 or later. I obtained identical original outputs and [the independent log](check.log) ending in `PASS`. The original screen also printed exchange diagnostics. The packaged script retains the four reviewed fields only.

```sh
c++ -O2 -std=c++17 ../gen.cpp -o regenerate
./regenerate > recomputed.txt 2> summary.log
cmp ../reps.txt recomputed.txt
cmp ../summary.log summary.log
(cd .. && python3 -B screen.py) | diff -u ../screen.log -
python3 -B verify.py | diff -u check.log -
```
