# Verification of the saturated-page exclusion

**Formal verification.** ⬜ None. The [primary checker](check.py) tests literal packings and covers and composes three integer matching computations. The [independent review](review/README.md) records the separate graph reconstruction and replay.

From this directory, use Python 3.10 or later, a C++20 compiler and the standard patch utility used by the predecessor catalogue. To regenerate the catalogue and replay all checks, run

```sh
catalogue=$(mktemp)
python3 -B check.py --save-catalogue "$catalogue"
python3 -B review/check.py data --high .. --survivors "$catalogue"
```

To replay from an already regenerated catalogue, run `python3 -B check.py --survivors "$catalogue"`. The [recorded run](replay.txt) lists both completion counts. The verifier reconstructs the 515 rooted pairs directly and compares them with the published signature order. It checks 1,053 distinct core templates in the eight core graphs, each nonempty and with all packed rims paid. A template can be assigned to many pairs. There are 10,656 assignments with $pq$ absent and 13,280 with $pq$ present. The [wing costs](wing.hpp) and [completion census](verify_wings.cpp) use neither an external optimizer nor floating-point arithmetic.

The proof search started with core restrictions of witnesses for the [one-and-two contact partition](../tight-page-89/README.md). For the remaining completions, enumerating core packings and minimal core triangle covers produced more shared templates. Every template is stored as literal vertices and edges and is verified from the stated hypotheses.

The [eligibility review](../../eligibility.md) records the original conjecture and the literature on bounded degree and book number. On December 12, 2026, searches for “Tuza”, “tight edges”, “six four-cliques”, “saturated pages”, “private neighbors” and “book five” included indexed GitHub and X results. No earlier statement of this contact exclusion appeared in those results. Indexed X coverage is limited. Tsujimura’s related reductions treat graphs of book number at most four under additional hypotheses. [Tuza’s paper](https://doi.org/10.1007/BF01787705) · [Tsujimura, version 2](https://arxiv.org/abs/2611.11128v2)

### Reusing the three-center search

The optional [exact search](search.cpp) takes the two three-bit private contact masks on the ordered opposite pages as command-line arguments. Each input row contains the presence bit for $pq$, the two-bit $op,oq$ mask and the three wing codes in center order $x,y,z$. Each wing stores four five-bit anchor rows and then its six internal edges in lexicographic pair order. The output gives the minimum total deficit, the centered core triangle packing bitmask, the selected core edge bitmask and the numbers of packings and minimal triangle covers searched. The bitmasks index the lexicographic lists of centered core triangles and of all core edges, respectively.

For example, an assignment at catalogue row 7,508 has minimum deficit zero.

```sh
c++ -O3 -std=c++20 search.cpp -o /tmp/tuza-core-search
echo '1 0 4083316 16125584 24982950' | /tmp/tuza-core-search 0 3
```

For a fixed core packing, retain all its packed noncenter rims. Any feasible core selection also contains an inclusion-minimal cover of the centered core triangles. Other selected boundary spokes can be bought independently in the respective wings. All other extra core edges can be dropped. It therefore suffices to try each packing against every minimal core triangle cover and add the three matching costs. The search computes an optimum for this three-center method.
