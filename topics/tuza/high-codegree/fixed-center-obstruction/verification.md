# Verification record

The labelled input for $H$ consists of its upper-triangular adjacency list. The independent graph check reconstructs it from the two site masks and their contacts with the five common neighbors. The first checker enumerates edge-disjoint packings in increasing triangle order. The second checker, written separately for this audit, includes or excludes triangles in decreasing order and tests each completed packing. Its cover search directly tries all three edges of an uncovered triangle, without the first checker's branch domination or cache. Both use the necessary and sufficient cover criterion in the proof.

## Commands and outcomes

Run the following in this folder with Python 3.10 or later and a C++20 compiler. The recorded runs used Python 3.13.5 and Apple Clang 21.0.0 on arm64.

~~~sh
python3 graph.py
python3 review_graph.py site-pair.txt
python3 graph.py --instance > /tmp/tuza-fork-instance.txt
c++ -std=c++20 -O3 check_packings.cpp -o /tmp/tuza-fork-check
/tmp/tuza-fork-check < /tmp/tuza-fork-instance.txt > /tmp/tuza-fork-counts.txt
cmp packing-counts.txt /tmp/tuza-fork-counts.txt
c++ -std=c++20 -O3 independent_packings.cpp -o /tmp/tuza-fork-replay
/tmp/tuza-fork-replay < /tmp/tuza-fork-instance.txt
~~~

Both enumerations finished. They checked 58,293,473 nonempty packings, with no admissible cover. The largest packing has 16 triangles and occurs 22 times. Two independent graph constructions and triangle enumerations agreed on the 29-vertex completion's edge multiplicities and eligible edges. The graph script also verified the alternative four-clique reduction, a packing of 20 triangles and an edge cover of size 31 in the completion. [Counts](packing-counts.txt) · [Detailed graph and transfer review](review.md)

The 17-vertex exhaustive test was developed by the Tuza agent. The orchestrator audited its equivalence with the reduction definition and separately implemented the second packing checker. The Tuza agent independently reviewed the orchestrator's extension from the induced subgraph to a completed graph. These are agent-assisted checks. Formal coverage is ⬜ None. The scope is this restricted reduction method. Tuza's factor-two conjecture remains open.
