import OriginalOccupationPhaseWindow
import ArchivedMixedCriterion
import AngularLedgerPlacement
import RepositoryLedgerGapSigns
import GridLaterBudgets

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open WitnessLedger Real LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- A single list supplies the ranks, the two original polynomials and all
dyadic endpoints. Its last rank immediately precedes the physical entrance. -/
theorem original_interlacing_of_physical_ledger {n k e v G : ℕ} {s : Slab} (c : SlabCertificate s)
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (haspect : n ≤ 20*k)
    (hK : s.minCutoff ≤ k) (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper)
    (check : occupationPhysicalCheck s n k e v G=true)
    (gaps : List Gap)
    (keys : rankIntervalCheck k n (OpenMathResearch.FiniteIncrement.rankCenter n+1) e gaps=true)
    (geometry : ∀ g ∈ gaps, originalGapPlacement g)
    (signs : ∀ g ∈ gaps, originalLedgerSign g.k g.n g.a (ledgerOldSign g.rank) ∧
      originalLedgerSign g.k g.n g.b (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.b (-(ledgerOldSign g.rank))) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_of_physical_entrance c hn hN hk hkn haspect hK hl hx check
  have eq := OpenMathResearch.FiniteIncrement.rankCenter_eq_floor n
  change OpenMathResearch.FiniteIncrement.rankCenter n=uniformJoinRank n at eq
  rw [eq] at keys
  intro j first _ last
  apply phase_window_of_ledger_rank keys _ _ first last
  · intro g hg
    have h := geometry g hg
    exact ⟨h.1,h.2.2⟩
  · intro g hg
    obtain ⟨old,lo,hi⟩ := original_ledger_phase_signs (signs g hg)
    exact ⟨Or.inr ⟨(geometry g hg).2.1,old⟩,lo,hi⟩

/-- One record names the lower size, the first analytic rank and the
numerator of its rational lower sine. -/
structure PhysicalLedgerTask where
  n : ℕ
  entrance : ℕ
  numerator : ℕ
  deriving DecidableEq

def physicalGapsAt (gaps : List Gap) (n : ℕ) : List Gap := gaps.filter (fun g => g.n=n)

def PhysicalLedgerTask.checkRegion (t : PhysicalLedgerTask) (region : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) (gaps : List Gap) : Bool :=
  decide (251 ≤ t.n ∧ t.n < 10000 ∧ 8 ≤ k ∧ 2*k ≤ t.n ∧ t.n ≤ 20*k) &&
    region t.n k t.entrance t.numerator &&
    rankIntervalCheck k t.n (OpenMathResearch.FiniteIncrement.rankCenter t.n+1) t.entrance (physicalGapsAt gaps t.n)

theorem original_interlacing_of_physical_region {region : ℕ → ℕ → ℕ → ℕ → Bool}
    (supply : ∀ {n k e v : ℕ}, region n k e v=true →
      ∃ s : Slab, Nonempty (SlabCertificate s) ∧ s.minCutoff ≤ k ∧
        s.lower ≤ (n:ℚ)/k ∧ (n:ℚ)/k ≤ s.upper ∧ occupationPhysicalCheck s n k e v 10000000=true)
    (k : ℕ) (t : PhysicalLedgerTask) (gaps : List Gap)
    (checked : t.checkRegion region k gaps=true) (geometry : ∀ g ∈ gaps, originalGapPlacement g)
    (signs : ∀ g ∈ gaps, originalLedgerSign g.k g.n g.a (ledgerOldSign g.rank) ∧
      originalLedgerSign g.k g.n g.b (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
      originalLedgerSign g.k (g.n+1) g.b (-(ledgerOldSign g.rank))) :
    StrictNegativeInterlacing (enumerator t.n k).divX (enumerator (t.n+1) k).divX (t.n-2) ∧
      WeakRealInterlacing (enumerator t.n k) (enumerator (t.n+1) k) := by
  obtain ⟨h,keys⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨limits,physical⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,hN,hk,hkn,haspect⟩ := of_decide_eq_true limits
  obtain ⟨s,⟨c⟩,hK,hl,hx,check⟩ := supply physical
  exact original_interlacing_of_physical_ledger c hn hN hk hkn haspect hK hl hx check
    (physicalGapsAt gaps t.n) keys (fun g hg => geometry g (List.mem_filter.mp hg).1)
    (fun g hg => signs g (List.mem_filter.mp hg).1)

#print axioms original_interlacing_of_physical_region
#print axioms original_interlacing_of_physical_ledger
end RepositoryQuotientAudit
