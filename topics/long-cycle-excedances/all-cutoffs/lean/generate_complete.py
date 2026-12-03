"""Join the original row pairs over the 80 closed physical intervals."""
import argparse
from pathlib import Path


def interval(k):
    first = 4*k
    for aspect, threshold in ((6,72),(7,74),(8,79),(9,87),(10,98)):
        if threshold <= k:
            first = aspect*k+1
    return max(251,first), min(999,13*k-1)


def render(output):
    output.mkdir(parents=True,exist_ok=True)
    keys = range(20,100)
    signature = []
    cases = []
    for k in keys:
        lo,hi = interval(k)
        signature.append(f"    (p{k} : ∀ n : ℕ, ({lo} ≤ n ∧ n ≤ {hi}) → P n {k})")
        cases.append(f"  · exact p{k} n ⟨lo,hi⟩")
    source = ["import PhysicalResidualIntervals", "", "set_option autoImplicit false",
              "set_option maxHeartbeats 4000000", "namespace RepositoryQuotientAudit", "",
              "theorem physical_cover_by_cutoff {P : ℕ → ℕ → Prop}", *signature,
              "    {n k : ℕ} (h : PhysicalResidual n k) : P n k := by",
              "  obtain ⟨lower,upper⟩ := physical_cutoff_bounds h",
              "  obtain ⟨lo,hi⟩ := physical_interval_of_residual h",
              "  interval_cases k", *cases, "", "#print axioms physical_cover_by_cutoff",
              "end RepositoryQuotientAudit", ""]
    (output/"PhysicalCutoffCover.lean").write_text("\n".join(source))
    imports = [f"import PhysicalLedgerCutoff{k}RootLists" for k in keys]
    calls = [f"    PhysicalLedgerCutoff{k}.original_interlacing_in_ranges" for k in keys]
    source = ["import PhysicalCutoffCover", *imports, "", "set_option autoImplicit false",
              "namespace RepositoryQuotientAudit", "open LongCycles LongCycleFinite", "",
              "theorem original_physical_residual {n k : ℕ} (h : PhysicalResidual n k) :",
              "    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧",
              "    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=",
              "  physical_cover_by_cutoff (P:=fun n k =>",
              "    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧",
              "    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k))", *calls,
              "    h", "", "#print axioms original_physical_residual", "end RepositoryQuotientAudit", ""]
    (output/"OriginalPhysicalResidual.lean").write_text("\n".join(source))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    render(parser.parse_args().output)
