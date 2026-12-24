# Sources and checks for the forest argument

24 December 2026. These are reviewed partial results for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). The [forest proof](forest.md) gives the inequality and equality characterization. The [quantitative refinement](deficit.md) gives a sharp deficit by number of trees. The general conjecture remains open. No priority claim. These checks are regressions by the proposing agent, with a [separate review](../forest-review-final.md) and no formal verification.

## Source comparison

Zsolt Tuza stated the conjecture in the [1990 abstract](https://link.springer.com/article/10.1007/BF01787705#Abs1) of *A conjecture on triangles of graphs*, Graphs and Combinatorics 6, 373–380. For every graph $G$ he asks for at most $2\nu(G)$ edges meeting all triangles, with $\nu(G)$ the maximum number of edge-disjoint triangles. His reference 7 credits the 1981 Eger contribution, p. 888. The subscription text was inaccessible. The current argument restricts the intersection structure of a subset of one maximum packing.

At commit 1a37944d654785dbfb68e5c51976d264e706f6dd, Ruilin Shi's *Tuza_Exchanges.tex* discusses the [forest formed by high edges](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L6448-L6458) for a different coefficient. The [joint first failure and pair theorem](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7379-L7418) concerns small deletions and pairs of prescribed triangles. The [exceptional triangles](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7778-L7844) are defined by a tip matching for a triangle in a strict minimal counterexample. Here we assume neither minimality nor a classified residual. Exceptionality is defined by membership in four- and five-clique units of one maximum packing. The [final path discussion](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7858-L7878) is relevant to the underlying [tip lemma](../../path.md). See also the [unit notes](../../checks.md) and [two-owner analysis](../../two.md). The [8 December 2026 preprint of Nguyen Minh Vuong](https://arxiv.org/abs/2612.12882v1) reports a general $8/3$ coefficient. [Magicalliuning's tight restrictions](https://gist.github.com/Magicalliuning/f1ba2afda72f22b8a3ea6f6648bc20a3) and [terminal parity](https://gist.github.com/Magicalliuning/e816764b9932965a35a77b16e3cb117b/598ab9bb9169e9a52ccdb8111925d634b0cd98e5) concern other obstruction structures. No proof here relies on those bounds or claims.

Indexed searches included `"Tuza" "triangle packing" "intersection graph" "forest" K4 K5 pairwise vertex intersections`, `"Tuza conjecture" "triangle packing" graph of a maximum packing vertex-intersection forest 2026`, `site:github.com "Tuza" "forest" "triangle" packing exceptional intersection graph`, `site:x.com "Tuza" "triangle" "forest" packing covering conjecture proof exceptional triangle packing graph`, and `site:x.com "Tuza" "packing" "intersection graph" triangles`. The two indexed X searches alone returned no results. GitHub CLI issue searches used `"Tuza" "forest" "triangle packing"`, `"Tuza" "intersection graph" "triangle packing"`, and `"Tuza" "exceptional" "packing" "triangles"`. GitHub CLI code searches used `"Tuza" "forest" "packing" "triangle"` and `"Tuza" "intersection graph" "triangle packing"`. All five returned empty arrays. These searches may miss gists, nondefault branches and unindexed posts. I found no matching theorem.

## Exact regressions

Use a C++17 compiler with the GCC or Clang integer bit-count builtins, and Python 3.10 or later. Keep assertions enabled. From this directory run

```sh
clang++ -O3 -std=c++17 -Wall -Wextra -pedantic check.cpp -o check
./check
python3 -B witnesses.py
```

The observed results with Apple Clang 21.0.0 and Python 3.13.5 follow.

```text
graphs 2097152, maximum packings 5280001, forests 3746656
forest packings with 0 exceptional owners 271086
forest packings with 1 exceptional owners 1029840
forest packings with 2 exceptional owners 1839670
forest packings with 3 exceptional owners 606060
forest packings with a tree of at least three owners 606060, with unit overlap 23940, equality 254706
type 3 owners 41580, among forests with at least two owners 10080, two-cross stars 608580, marked pairs 234360, exterior-tip matchings 2520
unit of order 4 request assignments 27
unit of order 5 request assignments 405
sharp pair vertices 8 edges 16 packing 3 cover 5
forced overlap vertices 7 edges 17 packing 4 cover 5
three stars vertices 12 edges 26 packing 5 cover 8
```

[check.cpp](check.cpp) examines every labeled simple graph on seven vertices. A minimum cover must pay at least one edge of a chosen triangle. Branching on its three edges gives an exact recurrence. For a packing choose one edge of this triangle. Skip that edge or use it in each possible triangle, and recurse on the unused edges. Enumerating the maximum branches gives each maximum packing exactly once. From the original definitions the checker identifies units and exceptional owners, rejects cyclic intersection graphs and checks the sharp bound, equality criterion, type 3 local lemma and forced overlap at each marked pair with an outside tip. Counts for stars, pairs and matchings refer to local occurrences within packing instances.

[witnesses.py](witnesses.py) enumerates every choice of no request or one incident packed-edge request per vertex in a four- or five-clique unit. For each assignment it tries all unit covers of minimum size and one more, checking the net saving. It also checks the sharp two-tree example and two other graphs with directly specified packings. The third graph realizes three different stars aimed at one common-tip owner. In this graph the children can pay the requested spokes themselves.
