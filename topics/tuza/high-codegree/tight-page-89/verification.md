# Verification of the common-neighbor partition exclusion

**Formal verification.** ⬜ None. The primary and independent certificate checkers use integer arithmetic, Python 3.10 or later, a C++20 compiler and the system patch utility used by the predecessor catalogue. The independent review reconstructed the family directly from the five observers in each pair and checked the transfer from three specified neighborhoods to every ambient graph. [Independent report](review/README.md)

Run these commands from this topic folder. The first regenerates the sorted 100,119-row tight-edge catalogue supplied to both checkers.

```sh
catalogue=$(mktemp)
python3 -B ../tight-page-expansion/check.py --save-catalogue "$catalogue"
python3 -B check.py --survivors "$catalogue"
python3 -B review/review.py . --survivors "$catalogue"
```

The independent checker can also regenerate the predecessor internally with `python3 -B review/review.py . --tight-root ../tight-edge-matching`. Both replays inspect the same [two-center literals](two-centers.jsonl.gz) and [three-center templates](three-centers.jsonl.gz), including the four two-center reductions previously recorded for the spanning-diamond selection. [Earlier verification](../four-clique-diamonds/verification.md)

Of 4,176 full-degree pairs with the required contact partition, six have a second incident tight edge, 4,142 have a literal two-center reduction, and 28 require a third center. The two possible adjacencies between the private neighbors give 56 cases and 1,152 templates.

| Replay | Third-center encodings | Matching extensions | Forced sixth page | Unresolved |
| --- | ---: | ---: | ---: | ---: |
| Four slots including vacancies | 13,712,020 | 13,712,008 | 12 | 0 |
| Only actual new neighbors | 13,670,020 | 13,670,008 | 12 | 0 |

The 42,000 additional encodings in the first row arise from interchangeable placements of zero-contact vacancies. Removing vacant slots preserves the graph. Both replays identify the same twelve book violations. [Primary output](replay.txt) · [Independent output](review/archive-run.txt) · [Independent predecessor rebuild](review/full-run.txt)

## Source and scope check

On 12 December 2026 we checked the exact local condition using the search terms `Tuza triangle packing covering degree eleven common neighbors six four cliques`, `site:github.com "Tuza" "tight" "degree eleven" four-cliques`, and `site:x.com "Tuza" "book number" "four-cliques"`. GitHub issue and repository searches also used `"Tuza" "degree eleven" "four-cliques"` and `Tuza triangle packing`. These bounded searches surfaced no external proof of this contact-partition exclusion. The X check covered indexed public posts. Sichen Wang’s preprint states a general packing–covering ratio of 165/59. The broader Tuza eligibility record documents the original statement and the separately credited external bounds. [Wang’s theorem](https://sichenwang.com/publications/tuza-conjecture/) · [Tuza eligibility and prior work](../../eligibility.md)
