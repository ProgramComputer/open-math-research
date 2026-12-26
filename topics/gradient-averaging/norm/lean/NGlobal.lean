import NScale

/-! Pass from actual runs to finite histories and bound every output score. -/
noncomputable section
namespace Stationarity
open Average

variable {d : ℕ} {σ : Fin 4 → ℝ} {x g : ℕ → V d} {v : ℕ → ℝ}
variable {f : V d → ℝ} {G : V d → V d} {o : V d}

lemma unit (t : SmoothConvex 1 f G) : Model 0 f G := by
  simpa only [Model, zero_div, zero_mul, add_zero, one_pow, one_mul] using
    (show (∀ p q, f p + dot (G p) (q-p) ≤ f q) ∧
      (∀ p q, Average.sq (G p - G q) ≤ (1:ℝ)^2 * Average.sq (p-q)) from t)

lemma at_min (t : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y) : G o = 0 := by
  have k := Average.upper (unit t) le_rfl o ((-1:ℝ) • G o)
  have m := ho (o + (-1:ℝ) • G o)
  apply sz
  simp only [Average.sq, md, dm] at k ⊢
  linarith

lemma actual {a : ℝ} (ha : a ∈ GapsNorm 1 1 h (Last 3)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (x g : ℕ → V d) (v : ℕ → ℝ),
      History x g ∧ Data x g v ∧ v 4 = 0 ∧ Average.sq (x 0) ≤ 1 ∧ a = Average.sq (g 3) := by
  obtain ⟨n,hn,F,P,b,z,hf,ho,ini,run,rfl⟩ := ha
  let y : ℕ → V n := fun i => if i = 4 then b else z i
  refine ⟨n,hn,fun i => y i - b,fun i => P (y i),fun i => F (y i) - F b,
    ?_,?_,by simp [y],by simpa [y] using ini,?_⟩
  · constructor
    · simp [y]
    · simp [y, at_min hf ho]
    · simpa [y, h, sub_right_comm] using congrArg (fun w => w - b) (run 0)
    · simpa [y, h, sub_right_comm] using congrArg (fun w => w - b) (run 1)
    · simpa [y, h, sub_right_comm] using congrArg (fun w => w - b) (run 2)
  · intro i j
    simpa only [C, sub_sub_sub_cancel_right] using data_of_model (unit hf) y i j
  · rw [last_value]
    rfl

private lemma radius (t : SmoothConvex 1 f G) (ho : ∀ y, f o ≤ f y)
    (u : V d) (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 2) :
    Average.sq (u - l • G u - o) ≤ Average.sq (u-o) := by
  have h1 := interp (unit t) le_rfl le_rfl (by norm_num) u o
  have h2 := interp (unit t) le_rfl le_rfl (by norm_num) o u
  have h3 : Average.sq (G u) ≤ dot (G u) (u-o) := by
    simp only [Q, at_min t ho, Average.sq, sd, zd, dc] at h1 h2 ⊢
    linarith only [h1,h2]
  have h4 := mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hl')) (snn (G u))
  have h5 := mul_le_mul_of_nonneg_left h3 hl
  simp only [Average.sq, sd, md, dc] at h4 h5 ⊢
  linarith only [h4,h5]

lemma two_dot (u y : V d) : 2 * dot u y - Average.sq u ≤ Average.sq y := by
  have a := snn (u - y)
  simp only [Average.sq, ds, sd, dc y u] at a ⊢
  linarith only [a]

lemma bounded (hs : Simplex σ) : BddAbove (GapsNorm 1 1 h σ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n,_,F,P,b,z,hf,ho,ini,run,rfl⟩
  have within (i : ℕ) (hi : i ≤ 3) : Average.sq (z i - b) ≤ 1 := by
    induction i with
    | zero => simpa using ini
    | succ i ih =>
      let j : Fin 3 := ⟨i,hi⟩
      have hj : 0 ≤ h j ∧ h j ≤ 2 := by unfold h; split <;> norm_num
      have hr : z (i+1) = z i - h j • P (z i) := by simpa only [div_one] using run j
      rw [hr]
      exact (radius hf ho _ _ hj.1 hj.2).trans (ih (by omega))
  let w := Output σ z - b
  have each (i : Fin 4) :
      σ i * (2 * dot w (z i.val - b) - Average.sq w) ≤ σ i * 1 := by
    exact mul_le_mul_of_nonneg_left ((two_dot _ _).trans (within i.val (by omega))) (hs.1 i)
  have eq : w = σ 0 • (z 0-b) + σ 1 • (z 1-b) + σ 2 • (z 2-b) + σ 3 • (z 3-b) := by
    funext j
    simp only [w, Output, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum4]
    norm_num
    linarith only [congrArg (fun a => a * b j) (mass hs)]
  have d := congrArg (dot w) eq
  simp only [ad, md] at d
  have r := (unit hf).2 (Output σ z) b
  rw [at_min hf ho, sub_zero] at r
  apply le_trans r
  change Average.sq w ≤ 1
  have m := congrArg (fun a => a * Average.sq w) (mass hs)
  have e0 := each 0
  have e1 := each 1
  have e2 := each 2
  have e3 := each 3
  norm_num only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 by decide,
    show (3 : Fin 4).val = 3 by decide] at e0 e1 e2 e3
  linarith! only [mass hs, m, e0, e1, e2, e3, d]

end Stationarity
