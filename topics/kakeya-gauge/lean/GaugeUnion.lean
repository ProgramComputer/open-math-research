import GaugeDefs

/-! Combining finitely many covers. The index types and diameters may vary between cells. -/

namespace Needle

theorem combine (E : Set (ℝ × ℝ)) (u a δ C : ℝ) (n : ℕ) (hn : 0 < n) (ha : 0 < a)
    (h : ∀ j : Fin n, Cheap (Slab E (u + j.val*a) a) δ C) :
    Cheap (Slab E u (n * a)) δ (n * C) := by
  choose ι inst c d hdiam hcover hcost using h
  let fam (j : Fin n) : Fintype (ι j) := inst j
  refine ⟨Σ j : Fin n, ι j, inferInstance, fun i => c i.1 i.2, fun i => d i.1 i.2,
    fun i => hdiam i.1 i.2, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj⟩ := grid p.1 u a n hn ha hp.2
    obtain ⟨i, hi⟩ := hcover j p ⟨hp.1, hj⟩
    exact ⟨⟨j, i⟩, hi⟩
  · rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun j _ => hcost j
      _ = _ := by simp

theorem partition_slab (E : Set (ℝ × ℝ)) (u L δ C : ℝ) (n : ℕ)
    (hn : 0 < n) (hl : 0 < L)
    (h : ∀ j : Fin n, Cheap (Slab E (u + j.val * (L/n)) (L/n)) δ (C/n)) :
    Cheap (Slab E u L) δ C := by
  have aux := combine E u (L/n) δ (C/n) n hn (by positivity) h
  rwa [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at aux

end Needle
