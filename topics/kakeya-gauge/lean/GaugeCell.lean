import GaugeDefs

/-!
One cell of a sweep. The prefix multiplicity and the number of horizontal
subintervals cancel the square of the dyadic factor in the diameter.
-/

noncomputable section
namespace Needle

private theorem log_diameter (k D : ℕ) (a : ℝ) (ha : 0 < a)
    (ha' : 1 / (D : ℝ)^2 ≤ a) (hD : 1 ≤ D) (hk : k ≤ 2 * D) :
    1 + Real.log (1 / (256 * (a / 2^k))) ≤ 5 * D := by
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hD0 : (0 : ℝ) < D := by linarith
  have haux : 1 ≤ a * (D : ℝ)^2 := (div_le_iff₀ (by positivity)).mp ha'
  have hc : 1 / (256 * (a / 2^k)) ≤ 2^k * (D : ℝ)^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 256 * (a * (D : ℝ)^2) := by linarith
      _ = _ := by field_simp
  have hlog := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have h₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hk' : (k : ℝ) ≤ 2 * D := by exact_mod_cast hk
  push_cast at hlog
  linarith only [hlog, hD1, hk', mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k),
    Real.log_le_sub_one_of_pos hD0]

private theorem log_factor (D M : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hu : L ≤ 5 * D) (hM : 1 ≤ M) (hd : D ≤ 3^(2*M)) :
    1 + Real.log L ≤ 9 * M := by
  have hd' : (D : ℝ) ≤ 3^(2*M) := by exact_mod_cast hd
  have hc : L ≤ 5 * (3 : ℝ)^(2*M) := hu.trans (by gcongr)
  have hlog := Real.log_le_log (by linarith) hc
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  have hM' : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have h₃ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith only [hlog, hM', mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) M),
    Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)]

private theorem cell_cost (k D M : ℕ) (a : ℝ) (ha : 0 < a)
    (ha' : 1 / (D : ℝ)^2 ≤ a) (hone : 256 * (a / 2^k) ≤ 1)
    (hD : 1 ≤ D) (hk : k ≤ 2 * D) (hM : 1 ≤ M) (hd : D ≤ 3^(2*M)) :
    (2 : ℝ)^k * 2^k * wide (256 * (a / 2^k)) ≤ 100000000 * a^2 * D * M := by
  let d := 256 * (a / 2^k)
  let L := 1 + Real.log (1 / d)
  have hd0 : 0 < d := by unfold d; positivity
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hd0).mpr hone))
  have hA : L ≤ 5 * D := log_diameter k D a ha ha' hD hk
  have hB := log_factor D M L hL hA hM hd
  have hB0 : 0 ≤ 1 + Real.log L := add_nonneg zero_le_one (Real.log_nonneg hL)
  calc
    _ = 256^2 * a^2 * L * (1 + Real.log L) := by
      change (2 : ℝ)^k * 2^k * (d^2 * L * (1 + Real.log L)) = _
      unfold d
      field_simp
    _ ≤ 256^2 * a^2 * (5 * D) * (9 * M) := by gcongr
    _ = 2949120 * a^2 * D * M := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Cover a width-a cell when its vertical fibres lie within 32 dyadic
subinterval widths of one of the prefix graphs. -/
theorem cell (E : Set (ℝ × ℝ)) (k D M : ℕ) (u a δ : ℝ)
    (ha : 0 < a) (ha' : 1 / (D : ℝ)^2 ≤ a)
    (hsmall : 256 * a ≤ δ) (hone : 256 * a ≤ 1)
    (hD : 1 ≤ D) (hk : k ≤ 2*D) (hM : 1 ≤ M) (hd : D ≤ 3^(2*M))
    (hf : ∃ f : (Fin k → Bool) → ℝ → ℝ,
      (∀ w x y, |f w x - f w y| ≤ |x-y|) ∧
      ∀ p ∈ Slab E u a, ∃ w, |p.2 - f w p.1| ≤ 32 * a / 2^k) :
    Cheap (Slab E u a) δ (100000000 * a^2 * D * M) := by
  obtain ⟨f, hLip, hf⟩ := hf
  let r := a / 2^k
  let left (j : Fin (2^k)) := u + j.val * r
  have hr : 0 < r := by unfold r; positivity
  have hdiam : 256 * r ≤ 256 * a :=
    mul_le_mul_of_nonneg_left (div_le_self ha.le (one_le_pow₀ (by norm_num))) (by norm_num)
  refine ⟨(Fin k → Bool) × Fin (2^k), inferInstance,
    fun i => (left i.2, f i.1 (left i.2)), fun _ => 256 * r,
    fun _ => ⟨by positivity, hdiam.trans hsmall, hdiam.trans hone⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨w, hw⟩ := hf p hp
    have hx : p.1 ∈ Set.Icc u (u + ((2^k : ℕ) : ℝ) * r) := by
      unfold r
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)]
      exact hp.2
    obtain ⟨j, hj⟩ := grid p.1 u r (2^k) (by positivity) hr hx
    have hj' : |p.1 - left j| ≤ r := by
      rw [abs_of_nonneg (sub_nonneg.mpr hj.1)]
      exact sub_le_iff_le_add'.mpr hj.2
    have hw' : |p.2 - f w p.1| ≤ 32 * r := by
      unfold r
      rw [← mul_div_assoc]
      exact hw
    refine ⟨(w, j), ?_⟩
    change |p.1 - left j| ≤ 256 * r / 4 ∧ |p.2 - f w (left j)| ≤ 256 * r / 4
    refine ⟨by linarith only [hj', hr], ?_⟩
    apply (abs_sub_le p.2 (f w p.1) (f w (left j))).trans
    exact (add_le_add hw' ((hLip w _ _).trans hj')).trans (by linarith only [hr])
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact cell_cost k D M a ha ha' (hdiam.trans hone) hD hk hM hd

end Needle
