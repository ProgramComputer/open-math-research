import SidesBoundTest
import SideFactors

noncomputable section
namespace CellAverage

theorem via_sides_bound : SidesBoundTest := by
  intro n c d hc hd pc pd m j hj hm i
  have e : (m:ℝ) = i + (j:ℝ) := by
    have v : m = i+j := by unfold i; omega
    exact_mod_cast v
  constructor
  · intro hn
    have t : (n:ℝ) = 2*m := by exact_mod_cast hn
    apply (sideWeight_factored hc hd pc pd hj (by omega : 2*j < n)).trans_eq
    rw [t,e]
    congr 1 <;> ring
  intro hn
  have t : (n:ℝ) = 2*m-1 := by
    rw [hn,Nat.cast_sub (show 1 ≤ 2*m by omega)]
    push_cast
    rfl
  apply (sideWeight_factored hc hd pc pd hj (by omega : 2*j < n)).trans_eq
  rw [t,e]
  congr 1 <;> ring

#print axioms via_sides_bound
end CellAverage
