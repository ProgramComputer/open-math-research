import ExactBase

/-!
The coarse prefix cover from GaugeCell gives 4^k squares of half-side
33r, where r = a / 2^k. Subdivide each of them to the selected diameter
d. The cost only uses h d, even if h jumps immediately to the left of d.
-/

namespace ExactGauge

private theorem fine_axis (x c r d : ℝ) (M : ℕ) (hd : 0 < d) (hM : 0 < M)
    (hwidth : 264 * r ≤ (M : ℝ) * d) (hx : |x - c| ≤ 33 * r) :
    ∃ i : Fin M, |x - (c - 33 * r + i.val * (d / 4))| ≤ d / 4 := by
  have hx' : x ∈ Set.Icc (c - 33 * r) (c - 33 * r + (M : ℝ) * (d / 4)) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    constructor <;> linarith
  obtain ⟨i, hi⟩ := Needle.grid x _ (d / 4) M hM (by positivity) hx'
  refine ⟨i, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
  exact sub_le_iff_le_add'.mpr hi.2

theorem local_cell (E : Set Pt) (k : ℕ) (u a d δ : ℝ) (h : ℝ → ℝ)
    (ha : 0 < a) (hd : 0 < d) (hδ : d ≤ δ) (hda : d ≤ a / 2^k) (hh : 0 ≤ h d)
    (hf : ∃ f : (Fin k → Bool) → ℝ → ℝ,
      (∀ w x y, |f w x - f w y| ≤ |x-y|) ∧
      ∀ p ∈ Needle.Slab E u a, ∃ w, |p.2 - f w p.1| ≤ 32 * a / 2^k) :
    Fine (Needle.Slab E u a) h δ (1000000 * (a / d)^2 * h d) := by
  obtain ⟨f, hLip, hf⟩ := hf
  let r := a / 2^k
  have hr : 0 < r := by unfold r; positivity
  let M := ⌈264 * r / d⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hwidth : 264 * r ≤ (M : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hsize : (M : ℝ) ≤ 265 * r / d := by
    have hratio : 1 ≤ r / d := (one_le_div hd).mpr hda
    apply (Nat.ceil_lt_add_one (show 0 ≤ 264 * r / d by positivity)).le.trans
    rw [mul_div_assoc, mul_div_assoc]
    linarith only [hratio]
  let left (j : Fin (2^k)) := u + j.val * r
  let sub (c : ℝ) (i : Fin M) := c - 33 * r + i.val * (d / 4)
  refine ⟨((Fin k → Bool) × Fin (2^k)) × Fin M × Fin M, inferInstance,
    fun i => (sub (left i.1.2) i.2.1, sub (f i.1.1 (left i.1.2)) i.2.2),
    fun _ => d, fun _ => ⟨hd, hδ⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨w, hw⟩ := hf p hp
    have hx : p.1 ∈ Set.Icc u (u + ((2^k : ℕ) : ℝ) * r) := by
      unfold r
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)]
      exact hp.2
    obtain ⟨j, hj⟩ := Needle.grid p.1 u r (2^k) (by positivity) hr hx
    have hj' : |p.1 - left j| ≤ r := by
      rw [abs_of_nonneg (sub_nonneg.mpr hj.1)]
      exact sub_le_iff_le_add'.mpr hj.2
    have hw' : |p.2 - f w p.1| ≤ 32 * r := by
      unfold r
      rw [← mul_div_assoc]
      exact hw
    have hy : |p.2 - f w (left j)| ≤ 33 * r := by
      apply (abs_sub_le p.2 (f w p.1) (f w (left j))).trans
      exact (add_le_add hw' ((hLip w _ _).trans hj')).trans (by linarith)
    obtain ⟨ix, hix⟩ := fine_axis p.1 (left j) r d M hd hM hwidth (by linarith only [hr, hj'])
    obtain ⟨iy, hiy⟩ := fine_axis p.2 (f w (left j)) r d M hd hM hwidth hy
    exact ⟨((w, j), ix, iy), hix, hiy⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    apply mul_le_mul_of_nonneg_right _ hh
    calc
      _ ≤ (2:ℝ)^k * 2^k * ((265 * r / d) * (265 * r / d)) := by gcongr
      _ = 70225 * (a / d)^2 := by unfold r; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end ExactGauge
