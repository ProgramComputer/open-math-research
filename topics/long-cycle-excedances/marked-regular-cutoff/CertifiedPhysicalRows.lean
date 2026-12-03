import OriginalPhysicalGapCriterion

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate WitnessLedger

/-- A finite set of certified slabs suffices whenever one slab meets both
physical floors at the proposed entrance. -/
def certifiedPhysicalRegion (rows : List (Sigma SlabCertificate)) (n k e v : ℕ) : Bool :=
  rows.any fun r => decide (r.1.minCutoff ≤ k ∧ r.1.lower ≤ (n:ℚ)/k ∧ (n:ℚ)/k ≤ r.1.upper) &&
    occupationPhysicalCheck r.1 n k e v 10000000

theorem original_interlacing_of_certified_rows (rows : List (Sigma SlabCertificate))
    (k : ℕ) (t : PhysicalLedgerTask) (gaps : List Gap)
    (checked : t.checkRegion (certifiedPhysicalRegion rows) k gaps=true)
    (geometry : ∀ g ∈ gaps, originalGapPlacement g)
    (signs : ∀ g ∈ gaps, originalLedgerSign g.k g.n g.a (ledgerOldSign g.rank) ∧
      originalLedgerSign g.k g.n g.b (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.b (-(ledgerOldSign g.rank))) :
    StrictNegativeInterlacing (enumerator t.n k).divX (enumerator (t.n+1) k).divX (t.n-2) ∧
      WeakRealInterlacing (enumerator t.n k) (enumerator (t.n+1) k) := by
  apply original_interlacing_of_physical_region (region := certifiedPhysicalRegion rows) _ k t gaps checked geometry signs
  intro n k e v ok
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp ok
  obtain ⟨limits,physical⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk,lo,hi⟩ := of_decide_eq_true limits
  exact ⟨r.1,⟨r.2⟩,hk,lo,hi,physical⟩

#print axioms original_interlacing_of_certified_rows
end RepositoryQuotientAudit
