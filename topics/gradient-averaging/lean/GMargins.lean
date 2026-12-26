import GBounds
import GDir0
import GDir1
import GDir2

/-! Three strictly positive directional derivatives above one common threshold. -/
noncomputable section
namespace Average

variable {d : ℕ} {σ : Fin 4 → ℝ} {f : V d → ℝ} {G : V d → V d}
    {o : V d} {x : ℕ → V d}

private lemma realized (h : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y)
    (run : Run 1 steps G x) :
    History (fun i => (if i = 4 then o else x i) - o)
      (fun i => G (if i = 4 then o else x i)) := by
  constructor
  · simp
  · simp [at_min h ho]
  · simpa [steps, sub_right_comm] using congrArg (fun p => p - o) (run 0)
  · simpa [steps, sub_right_comm] using congrArg (fun p => p - o) (run 1)
  · simpa [steps, sub_right_comm] using congrArg (fun p => p - o) (run 2)

private lemma directions (h : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y)
    (ini : sq (x 0 - o) ≤ (1:ℝ)^2) (run : Run 1 steps G x)
    (high : demonstrated ≤ f (x 3) - f o) :
    ∀ i : ℕ, i < 3 → (40:ℝ)/20093741 ≤ dot (G (x 3)) (x i - x 3) := by
  let y := fun i : ℕ => if i = 4 then o else x i
  let z := fun i => y i - o
  let g := fun i => G (y i)
  let v := fun i => f (y i)
  have q : History z g := realized h ho run
  have dta : Data z g v := by
    intro i j
    have a := data_of_model (unit_model h) y i j
    simpa only [z, g, v, C, sub_sub_sub_cancel_right] using a
  have h0 := direction0 q dta
  have h1 := direction1 q dta
  have h2 := direction2 q dta
  norm_num [cut, demonstrated, z, g, v, y, sub_sub_sub_cancel_right]
    at h0 h1 h2 high ini
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · linarith only [h0,high,ini]
  · linarith only [h1,high,ini]
  · linarith only [h2,high,ini]

theorem gain (hs : Simplex σ) (h : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y)
    (ini : sq (x 0 - o) ≤ (1:ℝ)^2) (run : Run 1 steps G x)
    (high : demonstrated ≤ f (x 3) - f o) :
    f (x 3) + 40 * (1 - σ 3) / 20093741 ≤ f (Output σ x) := by
  have a := h.1 (x 3) (Output σ x)
  rw [averaged hs, sub_self] at a
  simp only [ad, md, zd] at a
  have b := directions h ho ini run high
  linarith only [a, mass hs,
    mul_le_mul_of_nonneg_left (b 0 (by decide)) (hs.1 0),
    mul_le_mul_of_nonneg_left (b 1 (by decide)) (hs.1 1),
    mul_le_mul_of_nonneg_left (b 2 (by decide)) (hs.1 2)]

end Average
