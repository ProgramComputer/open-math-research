import FinitePrefixExterior
import FiniteTwoCycleWindows
import TwoCycleOriginalDeterminant
import PointedMiddleInterlacing

set_option autoImplicit false

namespace RepositoryQuotientAudit
open LongCycles
open LongCycleFinite (StrictNegativeInterlacing)
open OpenMathResearch.LongCycleExcedances FinitePrefix FiniteSigns

/-- Check the short exact prefixes before the seam, and use the already
verified literal two-cycle determinant on every complementary phase cell. -/
theorem original_two_cycle_interlacing_of_checked_windows {n k : ℕ}
    (hn : 192 ≤ n) (hN : n ≤ 250) (hk : 2 ≤ k) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k)
    (p q : List ℕ)
    (hp : ∀ i < p.length, (coefficient p i:ℝ) = (canonicalReducedRow n k).coeff i)
    (hq : ∀ i < q.length, (coefficient q i:ℝ) = (canonicalReducedRow (n+1) k).coeff i)
    (seamBits : ℕ) (windows : List FinitePrefix.Window) (h : windowsOK n seamBits p q windows = true) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_from_pointed_middle (by omega) hk (by omega)
  · intro θ hsin hcos hband
    exact (by norm_num : (0:ℝ) < 1/12).trans
      (two_cycle_original_determinant hn hk hlo hhi hsin hcos hband)
  · simp only [windowsOK,Bool.and_eq_true_iff] at h
    obtain ⟨⟨hw,ho⟩,he⟩ := h
    have ⟨hcount,hseam⟩ := of_decide_eq_true hw
    have horder := of_decide_eq_true ho
    have hrank : uniformJoinRank n = windows.length := by
      rw [hcount]
      exact finite_two_cycle_front_rank hn hN
    let a (i : Fin windows.length) := (windows.get i).lower
    let b (i : Fin windows.length) := (windows.get i).upper
    let bits (i : Fin windows.length) := (windows.get i).bits
    have good (i : Fin windows.length) : windowOK n p q seamBits i.val (windows.get i) = true := by
      have hi : i.val < (windows.zipIdx 0).length := by simpa only [List.length_zipIdx] using i.isLt
      have eq := List.all_eq_true.mp he (windows.zipIdx 0)[i.val] (List.getElem_mem hi)
      simpa only [List.getElem_zipIdx,zero_add,List.get_eq_getElem] using eq
    have each (i : Fin windows.length) := good i
    simp only [windowOK,Bool.and_eq_true_iff] at each
    have hseam' : 100*n ≤ 69*seamBits*(windows.length+1) := by rwa [hcount]
    apply exterior_from_prefix_windows (by omega) hk hrank hseam' p q hp hq a b bits
    · exact fun i => (of_decide_eq_true (each i).1.1.1).1
    · exact fun i => (of_decide_eq_true (each i).1.1.1).2.1
    · exact fun i j hij => horder.rel_get_of_lt hij
    · exact fun i => (of_decide_eq_true (each i).1.1.1).2.2
    · exact fun i => (each i).1.1.2
    · exact fun i => (each i).1.2
    · exact fun i => (each i).2

#print axioms original_two_cycle_interlacing_of_checked_windows
end RepositoryQuotientAudit
