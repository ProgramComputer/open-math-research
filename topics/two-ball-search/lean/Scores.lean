import Basic

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

/-- Twice the variable part of the new-row cost before biasing the
last-ball order. -/
def score (s : Finset ℕ) (c t : ℕ → ℝ) (x j : ℕ) :=
  (1+t j)*c j - c x*t j + ∑ h ∈ s, c h * max (t j) (t h)

/-- The difference of the two sums is at most D times the unused
part of the delay bound at i. -/
private theorem score_gap {s : Finset ℕ} {c t : ℕ → ℝ} {x i j : ℕ} {b : ℝ}
    (hp : Pos (insert x s) c) (hc : ∀ i ∈ s, c i ≤ c x)
    (ht : ∀ i ∈ insert x s, 0 ≤ t i ∧ t i ≤ b)
    (hi : i ∈ insert x s) (hj : j ∈ insert x s) :
    score s c t x j - score s c t x i ≤ c x + max (c x) (D c s) * b := by
  have hcj : c j ≤ c x := by
    rcases mem_insert.mp hj with rfl|h
    · exact le_rfl
    exact hc _ h
  have hh : (∑ h ∈ s, c h * max (t j) (t h)) -
      (∑ h ∈ s, c h * max (t i) (t h)) ≤ D c s * (b-t i) := by
    rw [← sum_sub_distrib,D,sum_mul]
    refine sum_le_sum fun h hm => ?_
    have hh' : h ∈ insert x s := mem_insert_of_mem hm
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hp h hh').le
    exact sub_le_sub (max_le (ht j hj).2 (ht h hh').2) (le_max_left _ _)
  have hleft := mul_le_mul_of_nonneg_left hcj
    (show 0 ≤ 1 + t j from add_nonneg zero_le_one (ht j hj).1)
  have hright := mul_nonneg
    (show 0 ≤ 1 + t i from add_nonneg zero_le_one (ht i hi).1) (hp i hi).le
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left (c x) (D c s)) (ht i hi).1
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right (c x) (D c s))
    (sub_nonneg.mpr (ht i hi).2)
  unfold score
  linarith only [hh,hleft,hright,h₁,h₂]

/-- Normalize the scores to the unit interval. The bias in the event
of no delay then cancels all variation between the new-row costs. -/
theorem scores {s : Finset ℕ} {c t : ℕ → ℝ} {x : ℕ} {b : ℝ}
    (hx : x ∉ s) (hp : Pos (insert x s) c) (hc : ∀ i ∈ s, c i ≤ c x)
    (ht : ∀ i ∈ insert x s, 0 ≤ t i ∧ t i ≤ b)
    (hbound : (D c (insert x s) + max (c x) (D c s)) * b ≤ D c s) :
    ∃ (z : ℕ → ℝ) (k : ℝ), (∀ j ∈ insert x s, 0 ≤ z j ∧ z j ≤ 1) ∧
      ∀ j ∈ insert x s, c x + D c (insert x s) / 2 + score s c t x j / 2 +
        ((1-b)/2) * (∑ h ∈ insert x s, c h * (z h - z j)) = k := by
  let T := D c (insert x s)
  have hT : T = c x + D c s := D_insert hx
  have ha := hp x (mem_insert_self ..)
  have hb := le_trans (ht x (mem_insert_self ..)).1 (ht x (mem_insert_self ..)).2
  have hscale : c x + max (c x) (D c s) * b ≤ T * (1-b) := by
    change (T + max (c x) (D c s)) * b ≤ D c s at hbound
    linarith only [hbound,hT]
  have hpos := lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg ha (mul_nonneg (le_max_of_le_left ha.le) hb)) hscale
  obtain ⟨i,hi,hmin⟩ := exists_min_image (insert x s) (score s c t x) (insert_nonempty ..)
  let z := fun j => (score s c t x j - score s c t x i) / (T * (1-b))
  refine ⟨z, c x + T/2 + score s c t x i / 2 +
    (1-b)/2 * (∑ h ∈ insert x s, c h * z h), ?_, ?_⟩
  · intro j hj
    refine ⟨div_nonneg (sub_nonneg.mpr (hmin j hj)) hpos.le, ?_⟩
    exact (div_le_one hpos).mpr ((score_gap hp hc ht hi hj).trans hscale)
  intro j _
  have he : T * (1-b) * z j = score s c t x j - score s c t x i :=
    mul_div_cancel₀ _ hpos.ne'
  have hs : (∑ h ∈ insert x s, c h * (z h - z j)) =
      (∑ h ∈ insert x s, c h * z h) - T * z j := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,T,D]
  rw [hs]
  change c x + T / 2 + _ + _ = _
  linarith only [he]

end PairSearch
end
