# Verification of the degree-seven deletion test

24 December 2026. ProgramComputer with OpenAI Codex assistance. Refs [#343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Formal verification — ⬜ None.** The result consists of a mathematical argument and exhaustive finite checks in Python. An independent C++17 implementation checks the finite reductions. No part has a Lean or Rocq proof in this package.

## What the checks establish

[Theorem 1 and Corollary 2](paper.pdf#page=1) give necessary conditions on a minimal violation of [Tuza’s inequality](https://link.springer.com/article/10.1007/BF01787705#Abs1) and a sufficient test on the input graph. A minimal violation has no isolated vertices and every subgraph with fewer edges satisfies the inequality. The argument uses the [six-degeneracy theorem](https://github.com/ProgramComputer/open-math-research/blob/ffe901650770a0e5d530a7e3c7be85c12757835a/topics/tuza/six-degenerate/paper.tex) and the local facts listed in [the source record](sources.md). The general conjecture and the case of arbitrary seven-degenerate graphs remain open.

| Part of the proof | Verification |
|---|---|
| [Sections 2–3](paper.pdf#page=3) | The paper proves the matching bounds, constructs the packing, avoids the forbidden pairs and shows that deleting degree-five vertices creates no new vertices of degree seven. |
| [Sections 4–5](paper.pdf#page=6) | [verify.py](verify.py) enumerates rooted links, pairs and marked links. It excludes every three-vertex path of degree-seven vertices, including a path with adjacent ends. See the [expected output](verify.log). |
| [Section 6](paper.pdf#page=10) | [mixed.py](mixed.py) checks the common clique for two degree-seven centers of codegree four. It also checks the link restriction for adjacent centers of degrees seven and eight. See the [expected output](mixed.log). The paper proves the perfect matching at degree eight and the conclusion about six neighbors of degree at least nine. |
| [Section 7](paper.pdf#page=11) | [obstruction.py](obstruction.py) shows that for every packing at the specified two centers, some admissible triangle-free remainder exceeds the cover budget. See the [expected output](obstruction.log) and the reviewer’s [direct proof](review.md#a-direct-check-of-the-codegree-three-obstruction). |

The positive reductions choose a packing before the exterior cover. They work for every triangle-free remainder allowed by the local information. In the obstruction the remainder can depend on the packing. The argument does not show that such a remainder arises from a minimum cover of the exterior.

## Independent checks

A fresh agent [checked the argument notes and scripts](review.md) against the original question, rederived the local counts and found no mathematical gap. The [independent enumeration](seven-review/audit.cc) uses global terminal graphs for three centers. It found 472 consistent paths among 742 possible identifications. The Python test also handles the 270 inconsistent specifications by allowing extra combinations of residual graphs. The two computations give the same exclusions.

The first path implementation reused some labels for different terminals on opposite sides. This could reject valid packings. The reviewed version assigns disjoint ranges to private and common labels, identifying private terminals only as specified. The rerun left all counts unchanged. The manuscript states which degrees refer to each graph, identifies the induced path that forbids a pair, and considers the first deletion touching the protected subgraph. These points address the reviewer’s requests. See the [separate manuscript review](manuscript-review.md) for the reading of the assembled paper.

## Reproduce the checks

Use Python 3.10 or later, a C++17 compiler supporting the Clang or GCC bit-count builtins, and `diff`. Leave assertions enabled in both languages. The publication checks also require Tectonic 0.17.0 with its default bundle, `curl` and internet access. The recorded runs used Python 3.13.5 and Apple Clang 21.0.0.

1. From the repository root, run the three main programs and compare standard output with the recorded files.

```sh
cd topics/tuza/seven-core
work=$(mktemp -d)
python3 -B verify.py > "$work/verify.log"
diff -u verify.log "$work/verify.log"
python3 -B mixed.py > "$work/mixed.log"
diff -u mixed.log "$work/mixed.log"
python3 -B obstruction.py > "$work/obstruction.log"
diff -u obstruction.log "$work/obstruction.log"
```

Each program must end in `PASS`. Expect no differences.

* The single-center table starts with 13,842 masks. The pair check leaves 182, 226, 7, 0 and 0 pairs for codegrees two through six. Seven marked shapes remain. The four path counts are 306, 272, 136 and 28. The two triangle checks cover 196,049 and 489,512 residual triples.
* The mixed test retains 162 of 1,707 cases at codegree three. All other cases reduce, including every case at codegrees four through six.
* The obstruction covers all 675 choices with a central triangle. Without a central triangle the separate lists have 15 and 105 full matchings.

2. From the same directory and shell, run the independent enumeration and the [short check](seven-review/witness.py) of the direct proof.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra seven-review/audit.cc -o "$work/check"
"$work/check" > "$work/audit.txt"
diff -u seven-review/audit.txt "$work/audit.txt"
python3 -B seven-review/witness.py > "$work/witness.txt"
diff -u seven-review/witness.txt "$work/witness.txt"
```

Both programs must end in `PASS`. Expect no differences from [audit.txt](seven-review/audit.txt) or [witness.txt](seven-review/witness.txt). All five programs reproduced their recorded output on 24 December 2026.

3. Return to the repository root to check the reviewed files, PDF and citations.

```sh
cd ../../..
python3 shared/manuscripts/check.py --build topics/tuza/seven-core/paper.tex
python3 shared/manuscripts/check.py --links topics/tuza/seven-core/paper.tex
```

Expect a `PASS` line for each command. The [shared checker](../../../shared/manuscripts/README.md) builds from a clean input directory. The two clean Tectonic builds of the manuscript matched byte for byte. The 16 distinct URLs in the PDF matched the source. Fifteen returned HTTP 200 and the cited six-degenerate file was verified in Git at its specified commit. All 13 pages were rendered and inspected. Later runs of the Markdown and manuscript link checks returned HTTP 502 for the Springer abstract. The link check reports this as an error. The earlier successful check and a separate inspection of the abstract and reference 7 confirmed the citation.

The [independent manuscript reader](manuscript-review.md) also verified Section 5.2 using one twelve-vertex graph. To reproduce this additional check, run from the repository root

```sh
python3 -B topics/tuza/seven-core/seven-review/tri_direct.py
```

Expect 196049 and 489512 triangle-free graphs, each followed by “all covered”. The final PDF retains 13 pages after the citation and wording corrections.
