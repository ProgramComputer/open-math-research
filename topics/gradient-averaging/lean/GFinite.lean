import GUpper
namespace Average

lemma sum4 (f : Fin 4 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp

lemma sum3 (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + f 2) := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
  simp

lemma positive (i : Fin 3) : 0 < steps i := by
  unfold steps
  split <;> norm_num

lemma last_valid : Simplex (Last 3) := by
  constructor
  · intro i
    unfold Last
    split <;> norm_num
  · rw [sum4]
    norm_num [Last]

variable {d : ℕ} {σ : Fin 4 → ℝ}

lemma last_value (x : ℕ → V d) : Output (Last 3) x = x 3 := by
  funext j
  unfold Output
  rw [sum4]
  norm_num [Last]

lemma mass (h : Simplex σ) : σ 0 + σ 1 + σ 2 + σ 3 = 1 := by
  have h1 := h.2
  rw [sum4] at h1
  simpa only [add_assoc] using h1

lemma averaged (h : Simplex σ) (x : ℕ → V d) (z : V d) :
    Output σ x - z = σ 0 • (x 0 - z) + σ 1 • (x 1 - z) +
      σ 2 • (x 2 - z) + σ 3 • (x 3 - z) := by
  funext j
  simp only [Output, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum4]
  change σ 0 * x 0 j + (σ 1 * x 1 j + (σ 2 * x 2 j + σ 3 * x 3 j)) - z j = _
  linarith only [congrArg (fun t => t * z j) (mass h)]

end Average
