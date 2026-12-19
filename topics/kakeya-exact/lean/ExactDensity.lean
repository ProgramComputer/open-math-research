import ExactBase

noncomputable section
namespace ExactGauge

private def strip (T c r : ℝ) : Finset ℤ :=
  Finset.Icc ⌊T * (c-r)⌋ ⌊T * (c+r)⌋

private theorem in_strip {T c r x : ℝ} (hT : 0 < T) (hx : |x - c| ≤ r) :
    ⌊T * x⌋ ∈ strip T c r := by
  rw [abs_le] at hx
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono (mul_le_mul_of_nonneg_left
    (show c-r ≤ x by linarith) hT.le), Int.floor_mono (mul_le_mul_of_nonneg_left
    (show x ≤ c+r by linarith) hT.le)⟩

private theorem strip_bound {T c r : ℝ} (h : 1 ≤ T*r) :
    ((strip T c r).card : ℝ) ≤ 4 * T * r := by
  unfold strip
  rw [Int.card_Icc]
  have hm : ⌊T * (c-r)⌋ ≤ ⌊T * (c+r)⌋ := Int.floor_mono (by linarith)
  have hn : 0 ≤ ⌊T * (c+r)⌋ + 1 - ⌊T * (c-r)⌋ := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  push_cast
  linarith [Int.floor_le (T * (c+r)), Int.lt_floor_add_one (T * (c-r))]

private def gridBox (T : ℝ) (c : Pt) (r : ℝ) : Finset (ℤ × ℤ) :=
  (strip T c.1 r) ×ˢ (strip T c.2 r)

private theorem in_gridBox {T r : ℝ} {c x : Pt} (hT : 0 < T) (hx : Near x c r) :
    pixel T x ∈ gridBox T c r :=
  Finset.mem_product.mpr ⟨in_strip hT hx.1, in_strip hT hx.2⟩

private theorem gridBox_bound (T : ℝ) (c : Pt) (r : ℝ) (h : 1 ≤ T*r) :
    ((gridBox T c r).card : ℝ) ≤ 16 * T^2 * r^2 := by
  unfold gridBox
  rw [Finset.card_product, Nat.cast_mul]
  have hv : 0 ≤ 4 * T * r := by linarith
  exact (mul_le_mul (strip_bound h) (strip_bound h) (by positivity) hv).trans
    (le_of_eq (by ring))

private def visits {N : ℕ} (p : Samples N → Pt) (T : ℝ) (u : ℤ × ℤ) : ℝ :=
  ∑ x, if pixel T (p x) = u then (1 : ℝ) else 0

private theorem visits_nonneg {N : ℕ} (p : Samples N → Pt) (T : ℝ) (u : ℤ × ℤ) :
    0 ≤ visits p T u := by
  unfold visits
  apply Finset.sum_nonneg
  intros
  split <;> norm_num

private theorem count_inside {N : ℕ} (p : Samples N → Pt) (T : ℝ)
    (S : Finset (Samples N)) (B : Finset (ℤ × ℤ))
    (h : ∀ x ∈ S, pixel T (p x) ∈ B) :
    (S.card : ℝ) ≤ ∑ u ∈ B, visits p T u := by
  unfold visits
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  calc
    _ = ∑ x ∈ S, if pixel T (p x) ∈ B then (1:ℝ) else 0 := by
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => ite_eq_left (h x hx))]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intros
      split <;> norm_num)

private theorem count_energy {N : ℕ} (p : Samples N → Pt) (T : ℝ)
    (B : Finset (ℤ × ℤ)) :
    (∑ u ∈ B, visits p T u ^ 2) ≤ energy N p T := by
  calc
    _ = ∑ u ∈ B, ∑ x, if pixel T (p x) = u then visits p T u else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [sq]
      conv_lhs => lhs; unfold visits
      rw [Finset.sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    _ ≤ ∑ x, visits p T (pixel T (p x)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_ite_eq]
      split
      · exact le_rfl
      · exact visits_nonneg _ _ _
    _ = _ := by
      unfold visits energy
      rw [Finset.sum_comm]

theorem pixel_density {N : ℕ} (p : Samples N → Pt) (T : ℝ) (hT : 0 < T)
    (S : Finset (Samples N)) {ι : Type} (E : Finset ι)
    (c : ι → Pt) (d : ι → ℝ) (h : ∀ i ∈ E, 1 ≤ T*d i)
    (cover : ∀ x ∈ S, ∃ i ∈ E, Near (p x) (c i) (d i)) :
    (S.card : ℝ)^2 ≤ 16 * (∑ i ∈ E, d i ^ 2) * (energy N p T * T^2) := by
  let B := E.biUnion fun i => gridBox T (c i) (d i)
  have hb : (B.card : ℝ) ≤ 16*T^2 * (∑ i ∈ E, d i ^ 2) := by
    rw [Finset.mul_sum]
    have hcard : B.card ≤ ∑ i ∈ E, (gridBox T (c i) (d i)).card :=
      Finset.card_biUnion_le
    have hreal := Nat.cast_le (α := ℝ) |>.mpr hcard
    rw [Nat.cast_sum] at hreal
    exact hreal.trans (Finset.sum_le_sum (fun i hi => gridBox_bound _ _ _ (h i hi)))
  have hc := count_inside p T S B (by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨i,hi,in_gridBox hT hxi⟩)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (visits p T)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have henergy := count_energy p T B
  refine (pow_le_pow_left₀ (by positivity) hc 2).trans (hcs.trans ?_)
  exact (mul_le_mul hb henergy (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (by positivity)).trans (le_of_eq (by ring))

end ExactGauge
