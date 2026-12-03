import OriginalPhysicalGapCriterion
import OccupationPhysicalSlabs

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open WitnessLedger Real LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

abbrev PhysicalLedgerTask.OK (t : PhysicalLedgerTask) := t.checkRegion physicalRegion

theorem original_interlacing_of_physical_task (k : ℕ) (t : PhysicalLedgerTask) (gaps : List Gap)
    (checked : t.OK k gaps=true) (geometry : ∀ g ∈ gaps, originalGapPlacement g)
    (signs : ∀ g ∈ gaps, originalLedgerSign g.k g.n g.a (ledgerOldSign g.rank) ∧
      originalLedgerSign g.k g.n g.b (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.b (-(ledgerOldSign g.rank))) :
    StrictNegativeInterlacing (enumerator t.n k).divX (enumerator (t.n+1) k).divX (t.n-2) ∧
      WeakRealInterlacing (enumerator t.n k) (enumerator (t.n+1) k) :=
  original_interlacing_of_physical_region physical_occupation_certificate k t gaps checked geometry signs

#print axioms original_interlacing_of_physical_task
end RepositoryQuotientAudit
