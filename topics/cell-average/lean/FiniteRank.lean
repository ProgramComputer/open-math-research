import CellPoly
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod

noncomputable section
namespace CellAverage
open Finset

/-- Eliminate one nonzero pivot at a time. The null vector only
needs a nonzero entry on the active set of rows. -/
theorem null_vector {I J : Type} (s : Finset I) (t : Finset J) (A : I → J → ℝ)
    (d : t.card < s.card) :
    ∃ u : I → ℝ, (∃ i ∈ s, u i ≠ 0) ∧ ∀ j ∈ t, ∑ i ∈ s, u i * A i j = 0 := by
  classical
  induction t using Finset.induction_on generalizing s A with
  | empty =>
    obtain ⟨i,hi⟩ : s.Nonempty := card_pos.mp (by simpa using d)
    exact ⟨fun _ => 1,⟨i,hi,one_ne_zero⟩,by simp⟩
  | @insert j t hj ih =>
    rw [card_insert_of_notMem hj] at d
    by_cases z : ∀ i ∈ s, A i j = 0
    · obtain ⟨u,b,h⟩ := ih s A (by omega)
      refine ⟨u,b,?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl|l'
      · exact sum_eq_zero (fun i hi => by rw [z i hi,mul_zero])
      · exact h l l'
    push Not at z
    obtain ⟨k,hk,p⟩ := z
    let B : I → J → ℝ := fun i l => A i l - A i j * (A k l/A k j)
    have v : t.card < (s.erase k).card := by
      rw [card_erase_of_mem hk]
      omega
    obtain ⟨w,⟨i,hi,a⟩,b⟩ := ih (s.erase k) B v
    let c := ∑ r ∈ s.erase k, w r * A r j
    let u : I → ℝ := fun r => if r = k then -c / A k j else w r
    refine ⟨u,⟨i,(mem_erase.mp hi).2,by simpa only [u,ite_eq_right (mem_erase.mp hi).1] using a⟩,?_⟩
    intro l hl
    have e : ∑ r ∈ s.erase k, u r * A r l = ∑ r ∈ s.erase k, w r * A r l := by
      apply sum_congr rfl
      intro r hr
      simp only [u,ite_eq_right (mem_erase.mp hr).1]
    rw [← add_sum_erase s _ hk,e]
    have q : u k = -c / A k j := ite_eq_left rfl
    rw [q]
    rcases mem_insert.mp hl with rfl|l'
    · rw [div_mul_cancel₀ _ p]
      exact neg_add_cancel _
    · have e' := b l l'
      simp only [B,mul_sub,← mul_assoc, sum_sub_distrib, ← sum_mul] at e'
      rw [sub_eq_zero.mp e']
      change -c / A k j * A k l + c * (A k l / A k j) = 0
      ring

end CellAverage
