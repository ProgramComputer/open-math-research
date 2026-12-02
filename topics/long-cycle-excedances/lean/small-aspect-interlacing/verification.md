# Small-aspect original-row verification

## Independent assembly review

An agent independently reviewed the original-row assembly. The reviewer authored supporting cutoff estimates. The final assembly was developed independently of the reviewer.

The middle witness theorem takes the literal polynomials `enumerator n k` and `enumerator (n+1) k` as explicit inputs. Both use the same negative evaluation point. Each angular normalization has a positive factor for its own row size. The case split includes old sizes $2k$ and $3k$ in the first slab, and it includes $4k$ in the second slab.

The exterior witnesses lie strictly below the common seam modulus and the middle witnesses lie strictly above it. Their concatenation gives $(n-2)/2$ increasing moduli between zero and one, with natural-number division. Each is a zero of the old row and carries the alternating sign of the actual successor. Dividing by the common factor $t$ shifts the successor exponent from $i+2$ to $i+1$. Reciprocal reflection reverses the half-list order and adds the old root at $-1$ exactly when the old quotient has odd degree. In that case the assembly uses the separate literal successor sign at $-1$. Reversal and negation of the complete increasing moduli yields the strictly ordered negative root lists in the conclusion.

The authenticated source declares `RepositoryQuotientAudit.original_small_aspect_interlacing` with assumptions `10000 ≤ n`, `2 ≤ k`, `2*k ≤ n` and `n ≤ 4*k`. Its conclusion is `StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2)` together with `WeakRealInterlacing (enumerator n k) (enumerator (n+1) k)`. The hosted log prints the axiom dependency report for this declaration. The theorem type above was read from the authenticated compiler input. [Exact source](OriginalSmallAspectInterlacing.lean)

## Hosted replay

The focused Linux job checked PR head `80c82cdbc4efabbc4d6651a404e4c4f16c8d2fe4` at GitHub's merge commit `d3f9b677221743e86153e11d8c938e95bab09735`. All 303 source hashes matched both trees. All 303 compiler-input hashes also matched the separately reconstructed inputs, including six compatibility ports in the dependency closure. Lean compiled the 303 modules, and bundled `leanchecker` replayed the eight designated modules. The 16 named axiom reports passed. The terminal declaration uses exactly `propext`, `Classical.choice` and `Quot.sound`. Its source and compiler input both have SHA-256 `57ae4bbb21763dfd57659e892a529e5f91999a065f2a9fe0b7177ef0e5ff0d83`. [Successful hosted job](https://github.com/ProgramComputer/open-math-research/actions/runs/46899774839/job/143526082432)

Lean 4.33.1 used compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and supplying source `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The common-pin object archive had SHA-256 `000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`. The authenticated report ZIP was artifact 15616932411, SHA-256 `882f2d57c97b15577be8382ef4e724140c863ddd49b091fd25d439e751a2d188`. The enclosed log has SHA-256 `281a99c2210c868b8d5233af5ddaffd941414b12b35a940d4d6578f9b759bb70`.

## Research integration replay

The focused replay at `d737e52e21042e51abdebfc9c549906fd505e30f` compiled the exact 303 Git sources and staged inputs in the research merge. The two updated dependencies are `AdaptiveFrontBounds.lean` and `AdaptiveFrontWeights.lean` from #355. They preserve the prior theorem statements. The focused job replayed the eight designated modules, including `OriginalSmallAspectInterlacing`, and audited 16 named declarations. The target again uses exactly `propext`, `Classical.choice` and `Quot.sound`. Artifact 15622810458 has ZIP SHA-256 `e99f9cec09221d05b2c93f7b43123d1f5c8204dd6aac8a5903a8a70835d4de42`. The enclosed log has SHA-256 `3ade5d41ca07ab476e186e3d6f9d56691340dce76ab62b2a6e301e8790566a37`. [Focused integration replay](https://github.com/ProgramComputer/open-math-research/actions/runs/46906420519/job/143549704855)
