import Average
import Mathlib.Data.Finset.Max

noncomputable section
namespace Vote
open Finset
variable {n m : ℕ} (P : Profile n m)

theorem top_sum (x : Fin m) : top P x = ∑ i, if P.rank i x = 1 then 1 else 0 := by
  simp [top]

theorem top_mass (hm : 1 ≤ m) : ∑ x, top P x = n := by
  simp_rw [top_sum]
  rw [sum_comm]
  have f (i : Fin n) : ∑ x, (if P.rank i x = 1 then 1 else 0 : ℕ) = 1 := by
    obtain ⟨x,e,u⟩ := P.once i 1 le_rfl hm
    rw [sum_eq_single x]
    · simp [e]
    · exact fun y _ hy => ite_eq_right fun h => hy (u y h)
    · simp
  simp [f]

theorem winner (hm : 1 ≤ m) : ∃ x, plurality P x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (top P)
    ⟨⟨0,hm⟩,mem_univ _⟩
  exact ⟨x,fun y => hx y (mem_univ _)⟩

theorem top_le (x : Fin m) : top P x ≤ n := by
  simpa [top] using card_filter_le univ (fun i => P.rank i x = 1)

theorem enough (hm : 1 ≤ m) (x : Fin m) (h : plurality P x) :
    n ≤ m * top P x := by
  have e := sum_le_sum (s := univ) (fun (i : Fin m) _ => h i)
  simpa [top_mass P hm] using e

theorem weighted (x : Fin m) (a b : ℝ) :
    (∑ i, if P.rank i x = 1 then a else b) =
      top P x * a + (n - (top P x:ℝ))*b := by
  have e (i) : (if P.rank i x = 1 then a else b) =
      ((if P.rank i x = 1 then 1 else 0 : ℕ):ℝ)*(a-b) + b := by
    split <;> simp
  simp_rw [e]
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, ← top_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem lower (x : Fin m) {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    (top P x:ℝ)*reach p m 1 + (n-(top P x:ℝ))*reach p m m ≤ above P x p := by
  rw [← weighted]
  apply sum_le_sum
  intro i _
  split
  · rename_i e; rw [e]
  · exact order hp h _ (P.valid i x).2


theorem upper (x : Fin m) {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    above P x p ≤ (top P x:ℝ)*reach p m 1 + (n-(top P x:ℝ))*reach p m 2 := by
  rw [← weighted]
  apply sum_le_sum
  intro i _
  split
  · rename_i e; rw [e]
  · have e := (P.valid i x).1
    exact order hp h _ (by omega)

theorem cap (x : Fin m) {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    above P x p ≤ n*reach p m 1 := by
  simpa [above] using sum_le_sum (s := univ)
    fun (i : Fin n) _ => order hp h m (P.valid i x).1

end Vote
end
