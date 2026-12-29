import Bernstein
import Indifference
import Orbit

noncomputable section
namespace Congestion
open Finset
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

lemma ignore_bit {E : Type} [Fintype E] (g : Game I E) (D O : Profile I E)
    (i : I) (b c : I → Bool) (eq : ∀ j, j ≠ i → b j = c j) :
    diff g D O i b = diff g D O i c := by
  have see : ∀ e : E, seen (mix D O b) i e = seen (mix D O c) i e := by
    intro e
    unfold seen
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only [mix,eq j (mem_erase.mp hj).1]
  simp only [diff,cost,see]

omit [Fintype I] [DecidableEq I] [Fintype K] in
lemma legal_left (a b : K → I → Bool) (W : K → ℝ) (hw : ∀ k, 0 ≤ W k) :
    Legal (game a b W hw) (orbit a) := fun _ => Or.inl rfl

omit [Fintype I] [DecidableEq I] [Fintype K] in
lemma legal_right (a b : K → I → Bool) (W : K → ℝ) (hw : ∀ k, 0 ≤ W k) :
    Legal (game a b W hw) (orbit b) := fun _ => Or.inr rfl

theorem dominant_of_balance (a b : K → I → Bool) (W : K → ℝ) (hw : ∀ k, 0 ≤ W k)
    (cancel : ∀ t : ℝ, bill (game a b W hw) (testTerm (orbit a) (orbit b) t) = 0) :
    Dominant (game a b W hw) (orbit a) := by
  let f := diff (game a b W hw) (orbit a) (orbit b)
  have point : ∀ s, ∑ i, f i s = 0 := by
    apply symmetric_zero (fun s => ∑ i, f i s)
    · intro s π
      exact Fintype.sum_equiv π _ _ (symmetry a b W hw s π)
    · intro t
      unfold f
      rw [mixed_bill,cancel]
  refine ⟨legal_left a b W hw, ?_⟩
  intro i s hs x hx
  rcases hx with rfl | rfl
  · exact le_rfl
  · have mask : ∃ u, s = mix (orbit a) (orbit b) u := by
      classical
      refine ⟨fun j => decide (s j = orbit a j),?_⟩
      funext j
      unfold mix
      by_cases h : s j = orbit a j
      · simp [h]
      · rw [ite_eq_right (by simpa using h)]
        exact (show s j = orbit a j ∨ s j = orbit b j from hs j).resolve_left h
    obtain ⟨u,rfl⟩ := mask
    exact sub_nonpos.mp (each_zero f (symmetry a b W hw)
      (ignore_bit _ _ _) point u i).le

end Congestion
