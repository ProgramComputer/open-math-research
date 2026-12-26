import VSumTest
import SidesBound
import VCompare
import VTelescope

noncomputable section
namespace CellAverage
open Finset

theorem via_v_sum : VSumTest := by
  intro n c d hc hd pc pd m hm
  by_cases e : m = 1
  · subst m
    norm_num
  have h : 2 ≤ m := by omega
  have rel (j : ℕ) (hj : 0 < j) (lt : j < m) :
      1 ≤ ((m-j:ℕ):ℝ) ∧ 1 ≤ (j:ℝ) ∧ (m:ℝ) = ((m-j:ℕ):ℝ)+j := by
    exact ⟨by exact_mod_cast (show 1 ≤ m-j by omega),by exact_mod_cast hj,
      by exact_mod_cast (show m = m-j+j by omega)⟩
  constructor
  · intro hn
    apply vTelescope 4096 vEven h
    intro j hj lt i
    obtain ⟨hi,hj',eq⟩ := rel j hj lt
    apply vEvenStep hi hj' eq
    have z := (via_sides_bound n c d hc hd pc pd m j hj lt).1 hn
    have cap : capacity n = ((m:ℝ)+1)*(2*(m:ℝ)+1) := by
      rw [hn,capacity]
      push_cast
      ring
    rw [cap] at z
    exact z
  intro hn
  apply vTelescope 32 vOdd h
  intro j hj lt i
  obtain ⟨hi,hj',eq⟩ := rel j hj lt
  apply vOddStep hi hj' eq
  have z := (via_sides_bound n c d hc hd pc pd m j hj lt).2 hn
  have cap : capacity n = (m:ℝ)*(2*(m:ℝ)+1) := by
    rw [hn,capacity,Nat.cast_sub (show 1 ≤ 2*m by omega)]
    push_cast
    ring
  rw [cap] at z
  exact z

#print axioms via_v_sum
end CellAverage
