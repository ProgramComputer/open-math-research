# Independent source review of the Nanoda opacity patch

**Pass for the selected proof-body checks, conditional on successful replay.**
I reviewed both hunks of `opaque-theorems.patch` (SHA-256
`9e7aaee3b6c36b987af64954246f59c38d1b6d02be88d52418b6df0b11f91153`)
against Nanoda `4c544ed4099c8227f07d5de77ad1e69fb0740a27`.
`git apply --check` passed on the supplied source snapshot.

The patch removes theorem constants from the lazy delta candidate lookup
(`get_applied_def`) and from the value lookup used by `unfold_def`
(`Env::get_declar_val`). Both changes suppress delta reduction of references
to theorem bodies. Constant type lookup, definition unfolding, proof
irrelevance, declaration parsing, and axiom filtering are unchanged. Theorems
remain theorem declarations with their original proof expressions. In
`ExportFile::check_declar`, the same branch validates each theorem statement,
infers the original body with `InferFlag::Check`, and compares its inferred
type with the stated type. The patch supplies no new conversion rule,
assumption, or route around the body check. It can change which reduction
paths succeed and how long they take.

The singleton lane configuration schedules each of 60416, 60423, 61082 and
61089 through that entry point against the same hash-pinned full export, and
records an index only after the call returns. A successful replay of all four
therefore independently type-checks those original bodies with the patched
Nanoda kernel and the same three-axiom allowlist. This source review did not run
the lanes. Full-proof coverage requires the matching successful receipts for
all other declarations on the identical export and the dependency/order audit
needed when checking with the whole environment loaded.
