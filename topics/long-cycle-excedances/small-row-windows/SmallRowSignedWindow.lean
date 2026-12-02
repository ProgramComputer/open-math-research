import OriginalSignedWindow
import OriginalFiniteIncrements

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real Set Polynomial OpenMathResearch.LongCycleExcedances

/-- A suppressed adjacent coefficient ratio gives an actual exterior root of
the original row with its strict successor sign. -/
theorem original_small_signed_window_of_suppression {n k h : ℕ} (hn : 251 ≤ n) (hN : n ≤ 999)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hh : 0 < h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊)
    (suppression : let α := windowAlpha (enumerator n k) n
      max (α h/α (h+1)) (α (h+1)/α h)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150) :
    let P := enumerator n k
    let Q := enumerator (n+1) k
    let u := (windowAlpha P n h/windowAlpha P n (h+1))*((h:ℝ)/((h:ℝ)+1))^n
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w)=0 ∧ 0<(-1:ℝ)^(h+1)*Q.eval (-w) := by
  apply original_signed_window_of_increment_bounds hn hk hkn hh hH
  · intro p q hp hq mesh hqH
    exact original_finite_relative_step hn hN hk hkn hp hq mesh hqH
  · intro j hj
    exact (original_small_row_far_color_ratios hn hN hk hkn hH hj).2.2.2.2
  · exact suppression

#print axioms original_small_signed_window_of_suppression
end RepositoryQuotientAudit
