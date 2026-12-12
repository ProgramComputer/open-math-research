# Verification record

**Lean or Rocq status.** ⬜ None. The proof uses exact finite certificates, an integer matching computation and integral maximum flow. Its scope is a structural restriction on a hypothetical edge-minimal counterexample. Agent-assisted review checked the original graph definitions, the literal reductions, both independent finite computations and the terminal flow argument. [Independent report](review/README.md)

Use Python 3.10 or later, a C++20 compiler, nauty’s graph generator and the standard patch utility. From this directory run

```sh
python3 -B check.py --geng nauty-geng --save-catalogue /tmp/tuza-two-route-catalogue.json
python3 -B review/verify.py --survivors /tmp/tuza-two-route-catalogue.json \
  --signatures ../review/signatures.json --routes data/routes.json \
  --saturated data/saturated.json --four ../../four-clique-diamonds/certificates/tight-exclusions.json \
  --literals data/reductions.jsonl.gz --geng nauty-geng
```

Systems installing the generator as `geng` use that executable in both commands. The primary command recomputes the predecessor catalogue. Both runs check every additional literal and optimize the incoming weights in the 16,085 remaining pairs. The bound of 96 on unmatched vertices holds on the complete raw five-marking domain. [Recorded independent output](review/replay.txt) · [Earlier source and eligibility review](../verification.md)

The potentials were discovered by linear programming and bounded-integer search. The proof checks use only the final integer vectors. The vertex and edge bounds compare the surviving matching with the entire ambient graph. The saturated-triangle count is certified separately from the two paths per edge.
