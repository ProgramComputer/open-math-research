import NCore

/-! Uniform dilation of interpolation data. The final update position can
differ from query 3, which is the chosen convex combination of the run. -/

noncomputable section
namespace Stationarity
open Average
variable {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ} {σ : Fin 4 → ℝ}

lemma Data.pair (a : Data x g v) (i j : ℕ) (hi : i < 5) (hj : j < 5) :
    C (g i) (g j) (x i) (x j) ≤ v i - v j :=
  a ⟨i, hi⟩ ⟨j, hj⟩

lemma Data.scale (a : Data x g v) (c : ℝ) :
    Data (fun i => c • x i) (fun i => c • g i) (fun i => c^2 * v i) := by
  intro i j
  have b := mul_le_mul_of_nonneg_left (a i j) (sq_nonneg c)
  simp only [C, Average.sq, ← smul_sub, md, dm] at b ⊢
  linarith only [b]

lemma Plan.scale (p : Plan σ x g) (c : ℝ) :
    Plan σ (fun i => c • x i) (fun i => c • g i) := by
  constructor
  · simp [p.grad]
  · rw [p.one, smul_sub, smul_comm c]
  · rw [p.two, smul_sub, smul_comm c]
  · funext j
    simp [p.out, drift]
    ring
  · simp [p.origin]

theorem realize (hd : 0 < d) (hs : Simplex σ)
    (p : Plan σ x g) (a : Data x g v) (ini : Average.sq (x 0) ≤ 1) :
    Average.sq (g 3) ∈ GapsNorm 1 1 h σ := by
  obtain ⟨f,G,m,_,hg⟩ :=
    Average.extend (fun i : Fin 5 => x i.val) (fun i => g i.val) (fun i => v i.val) a
  have hg' (i : ℕ) (hi : i < 5) : G (x i) = g i := hg ⟨i, hi⟩
  have hf : SmoothConvex 1 f G := by simpa [Model, SmoothConvex] using m
  refine ⟨d, hd, f, G, x 4, track x g, hf, ?_, ?_, ?_, ?_⟩
  · intro y
    simpa only [hg' 4 (by decide), p.grad, dz, add_zero] using hf.1 (x 4) y
  · simpa [track, p.origin] using ini
  · intro i
    have hi := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl|rfl|rfl
    · norm_num [h, track, hg' 0 (by decide), p.one]
    · norm_num [h, track, hg' 1 (by decide), p.two]
    · norm_num [h, track, hg' 2 (by decide)]
  · rw [p.average hs, hg' 3 (by decide)]

theorem dilate (hd : 0 < d) (hs : Simplex σ)
    (p : Plan σ x g) (a : Data x g v) {l : ℝ} (hl : 0 < l)
    (ini : Average.sq (x 0) ≤ l^2) :
    Average.sq (g 3) / l^2 ∈ GapsNorm 1 1 h σ := by
  have eq (y : V d) : Average.sq (l⁻¹ • y) = Average.sq y / l^2 := by
    rw [Average.sq, dm, md, Average.sq, div_eq_mul_inv, ← inv_pow, pow_two]
    ring
  rw [← eq]
  refine realize hd hs (p.scale l⁻¹) (a.scale l⁻¹) ?_
  exact (eq _).le.trans ((div_le_one (pow_pos hl 2)).mpr ini)

end Stationarity
