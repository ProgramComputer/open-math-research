# Verification record

The house exclusion and the four-clique corollary passed independent, non-blind, agent-assisted review on 12 December 2026. **Formal verification is ⬜ None.** The mathematical statement concerns an edge-minimal counterexample with maximum degree at most eleven and book number at most five. [Mathematical proof](proof.md) · [Independent review](review/README.md) · [Machine-readable review outcome](review/recorded-run.json)

The primary checker completed the full regeneration from a clean process using Python 3.13.5, Apple Clang 21.0.0 and the standard patch utility. The independent checker reconstructed the retained site catalogue, witnesses, pivot domains and matching choices. At the numerical cost and pair stages it uses outputs from the supplied implementations, compares the exceptional triples with those from the exploratory scan and checks canonicalization. Its finite certificates and the proof that they extend to arbitrary ambient graphs are both available for inspection. Reproduction uses Python’s standard library.

```sh
python3 -B check.py
python3 -B review/verify.py --upstream
```

| Enumerated object | Count |
|---|---:|
| Labelled admissible sites | 71,405,479 |
| Site types | 320,534 |
| Single-center reductions | 211,943 |
| Retained sites | 108,591 |
| Core templates | 32,990 |
| Expanded local packing and cover costs | 111,197,184 |
| Ordered site pairs with relative orientations | 23,584,010,562 |
| Exceptions before and after quotienting by symmetry | 4,004 and 1,858 |
| Canonical pairs after structural exclusions | 1,587 |
| Direct two-center or saturated-mark certificates | 1,488 |
| Explicit pivot pairs and labelled assignments | 97 and 848,982,960 |
| Compact pivot pairs and labelled assignments | 2 and 23,082,868 |
| Uncovered assignments across all 99 pivot pairs | 0 |

Of the 48,873 explicit pivot records, 47,893 give packings and 980 exhibit structural obstructions. There are 205,986 distinct conditions after taking the indicated label images within their groups. The 455 templates for the two compact cases were independently expanded and checked. The combined labelled total is 872,065,828. Sorted representatives in the compact checker and labelled assignments in the independent checker count different objects.

During exploration a two-center search still left 99 pairs. An independent verifier found uncovered assignments in provisional pivot files. Supplementing the 97 explicit datasets and using the six-anchor matching argument for the other two closed those gaps. Only the final, fully covered datasets enter the theorem. The existing missing-fork regression also passed after generalizing the shared comparison to path reversal and streaming its cost table.

From the repository root, the regression command is

```sh
python3 -B topics/tuza/high-codegree/missing-fork/review/audit.py --rebuild
```
