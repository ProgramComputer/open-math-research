# Verification record

The original problem is Tuza’s factor-two triangle packing–covering inequality. This package proves the missing-fork exclusion and the resulting two-shape corollary at maximum degree eleven and book number five. It uses exact graph certificates. **Lean and Rocq coverage is ⬜ None.** [Proof](proof.md) · [Source screen](sources.md)

## Replay

Run from this topic folder. The full replay requires Python 3.10 or newer, a C++20 compiler and the standard `patch` utility. It creates temporary files and uses the checked-in data and the earlier repository routines. The last-stage replay uses just Python.

~~~sh
python3 -B replay.py
python3 -B residual.py
~~~

The local replay used Python 3.13.5 and Apple Clang 21.0.0. A clean process completed the entire package on 12 December 2026 and returned zero. It regenerated all prices, found 1,057 exceptional ordered pairs, recovered exactly the 23 archived orbits and verified all final assignments. A first full-package invocation completed the site, template and pair stages and stopped when it reached a residual certificate file that was still being generated. Its partial output was excluded from the final verification count. The checks below describe completed stages.

| Check | Exact result |
|---|---:|
| Admissible labelled sites | 44,487,959 |
| Site types up to private permutations and the tip symmetry | 231,601 |
| Single-center reductions | 149,359 |
| Retained site types | 82,242 |
| Local packing and cover recipes expanded | 84,215,808 |
| Core templates independently expanded | 40,372 |
| Ordered pairs with relative tip orders | 13,527,493,128 |
| Ordered cases without a two-center template | 1,057 |
| Residual orbits before structural exclusions | 269 |
| Residual orbits after exclusions | 23 |
| Third-center assignments checked | 42,525,080 |
| Distinct certificate conditions within their groups | 69,968 |
| Uncovered third-center assignments | 0 |

The first site generator enumerated private graphs first. The second enumerated contact multisets first and reproduced all 231,601 site keys in the same order. Both single-center filters listed identical retained keys. A five-tip specialization of the earlier private-graph oracle rebuilt every price from a concrete packing and selection. All 84,215,808 prices agreed with those of the search. Two C++ implementations of the pair comparison obtained the same 1,057 exceptional triples. The third-center Python verifier starts from the stored edge sets and uses a different edge order from the search.

The residual check also passed with the rule requiring **every mark to touch one of the three exposed centers**. It enumerated the whole link of every marked center and used no saturated-edge shortcut. The 69,968 conditions comprise 69,714 packing–cover witnesses and 254 subgraphs violating a previously established structural condition.

An independent, agent-assisted reviewer reconstructed all single-center witnesses, every core template, the reduction of the 1,057 triples to 23 surviving pairs, and all labelled third-center assignments. The review distinguishes direct independent computations from the two-center price calculations it inspected. [Review and reproduction commands](review/README.md)
