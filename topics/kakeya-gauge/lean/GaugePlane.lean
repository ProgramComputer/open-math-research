import GaugeQuestion
import GaugeDefs

/-!
The coordinate swap gives the other half of the directions. Each covering
square fits strictly inside an open Euclidean disk. The same finite covers
control Lebesgue area and the two Hausdorff costs in the statement.
-/

open MeasureTheory

namespace Needle

private theorem segment (E : Set (ℝ × ℝ)) (hT : Tracks E) (u v : ℝ)
    (hn : u ^ 2 + v ^ 2 = 1) (hle : |v| ≤ |u|) :
    ∃ p : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, (p.1 + s * u, p.2 + s * v) ∈ E := by
  have hu : u ≠ 0 := by
    intro hu
    have hv : v = 0 := by simpa [hu] using hle
    norm_num [hu, hv] at hn
  have hu1 : |u| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v]) (by norm_num)
  have hm : |v / u| ≤ 1 := by
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hu)).mpr hle
  obtain ⟨b, hb⟩ := hT (v / u) hm
  have hx : ∃ x : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s * u ∈ Set.Icc (0 : ℝ) 1 := by
    rcases le_total 0 u with hu0 | hu0
    · refine ⟨0, fun s hs => ?_⟩
      rw [zero_add]
      exact ⟨mul_nonneg hs.1 hu0, (mul_le_of_le_one_left hu0 hs.2).trans (le_abs_self u |>.trans hu1)⟩
    · refine ⟨1, fun s hs => ?_⟩
      constructor
      · have hu' := (abs_le.mp hu1).1
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (neg_nonneg.mpr hu0)]
      · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.1 hu0)
  obtain ⟨x, hx⟩ := hx
  refine ⟨(x, v / u * x + b), fun s hs => ?_⟩
  have heq : v / u * x + b + s * v = v / u * (x + s * u) + b := by
    field_simp
    ring
  change (x + s * u, v / u * x + b + s * v) ∈ E
  rw [heq]
  exact hb _ (hx s hs)

private theorem all_directions (E : Set (ℝ × ℝ)) (hT : Tracks E) (u v : ℝ)
    (hn : u ^ 2 + v ^ 2 = 1) :
    ∃ p : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (p.1 + s * u, p.2 + s * v) ∈ E ∪ Prod.swap '' E := by
  rcases le_total |v| |u| with h | h
  · obtain ⟨p, hp⟩ := segment E hT u v hn h
    exact ⟨p, fun s hs => Or.inl (hp s hs)⟩
  · obtain ⟨p, hp⟩ := segment E hT v u ((add_comm _ _).trans hn) h
    exact ⟨p.swap, fun s hs => Or.inr ⟨_, hp s hs, rfl⟩⟩

private theorem both_copies {E : Set (ℝ × ℝ)} {δ C : ℝ} (h : Cheap E δ C) :
    Cheap (E ∪ Prod.swap '' E) δ (C + C) := by
  obtain ⟨ι, hι, c, d, hd, hcov, hsum⟩ := h
  refine ⟨ι ⊕ ι, inferInstance, Sum.elim c (Prod.swap ∘ c), Sum.elim d d, ?_, ?_, ?_⟩
  · rintro (i | i) <;> exact hd i
  · rintro p (hp | ⟨q, hq, rfl⟩)
    · obtain ⟨i, hi⟩ := hcov p hp
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := hcov q hq
      exact ⟨Sum.inr i, hi.2, hi.1⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hsum hsum

private theorem ball {p c : ℝ × ℝ} {d : ℝ} (hd : 0 < d) (h : Fits p c d) :
    (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < (d / 2) ^ 2 := by
  obtain ⟨hx, hy⟩ := h
  have hx' := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hy' := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  linarith only [hx', hy', sq_pos_of_pos hd]

private theorem costs {d : ℝ} (hd : 0 < d) (h : d ≤ 1) :
    d ^ 2 ≤ wide d ∧
    d ^ 2 * Real.log (1 / d) ≤ wide d ∧
    d ^ 2 * Real.log (1 / d) * Real.log (Real.log (1 / d)) ≤ wide d := by
  let x := Real.log (1 / d)
  have hx : 0 ≤ x := Real.log_nonneg ((one_le_div hd).mpr h)
  have hy : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have ha : d ^ 2 * (1 + x) ≤ wide d :=
    le_mul_of_one_le_right (by positivity) (by change 1 ≤ 1 + Real.log (1 + x); linarith)
  have hb : d ^ 2 * x ≤ d ^ 2 * (1 + x) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg d)
  have hc : Real.log x ≤ 1 + Real.log (1 + x) := by
    rcases hx.eq_or_lt with hz | hx'
    · rw [← hz, Real.log_zero, add_zero, Real.log_one]
      norm_num
    · exact (Real.log_le_log hx' (by linarith : x ≤ 1 + x)).trans (by linarith)
  refine ⟨(le_mul_of_one_le_right (sq_nonneg d) (by linarith)).trans ha, hb.trans ha, ?_⟩
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg d) hx)).trans
    (mul_le_mul_of_nonneg_right hb (by linarith))

private theorem area {E : Set (ℝ × ℝ)} {δ C : ℝ} (h : Cheap E δ C) :
    volume E ≤ ENNReal.ofReal C := by
  obtain ⟨ι, hι, c, d, hd, hcov, hsum⟩ := h
  let R (i : ι) := Set.Icc ((c i).1 - d i / 2) ((c i).1 + d i / 2) ×ˢ
    Set.Icc ((c i).2 - d i / 2) ((c i).2 + d i / 2)
  have hsub : E ⊆ ⋃ i, R i := by
    intro p hp
    obtain ⟨i, hi⟩ := hcov p hp
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hi.1
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hi.2
    have hdi := (hd i).1
    exact Set.mem_iUnion.mpr ⟨i, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  calc
    volume E ≤ volume (⋃ i, R i) := measure_mono hsub
    _ ≤ ∑ i, volume (R i) := measure_iUnion_fintype_le volume R
    _ = ENNReal.ofReal (∑ i, (d i) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (d i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [R]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        show (c i).1 + d i / 2 - ((c i).1 - d i / 2) = d i by ring,
        show (c i).2 + d i / 2 - ((c i).2 - d i / 2) = d i by ring,
        ENNReal.ofReal_pow (hd i).1.le, pow_two]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal
      ((Finset.sum_le_sum fun i _ => (costs (hd i).1 (hd i).2.2).1).trans hsum)

theorem plane (E : Set (ℝ × ℝ)) (hE : IsCompact E) (hT : Tracks E)
    (hc : ∀ δ ε : ℝ, 0 < δ → 0 < ε → Cheap E δ ε) : Claim := by
  have hc' (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : Cheap (E ∪ Prod.swap '' E) δ ε := by
    have h := both_copies (hc δ (ε / 2) hδ (half_pos hε))
    rwa [add_halves] at h
  refine ⟨E ∪ Prod.swap '' E, hE.union (hE.image continuous_swap), ?_, all_directions E hT, ?_⟩
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have h := area (hc' 1 ε zero_lt_one hε)
    simpa using h
  · intro δ ε hδ hε
    let r := min (δ / 2) ((1 / Real.exp 1) / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (by positivity)
    obtain ⟨ι, hι, c, d, hd, hcov, hsum⟩ := hc' r (ε / 2) hr (half_pos hε)
    have hlt := hsum.trans_lt (half_lt_self hε)
    refine ⟨ι, hι, c, d, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hi, hmin, _⟩ := hd i
      obtain ⟨h₁, h₂⟩ := le_min_iff.mp hmin
      exact ⟨hi, h₁.trans_lt (half_lt_self hδ), h₂.trans_lt (half_lt_self (by positivity))⟩
    · intro p hp
      obtain ⟨i, hi⟩ := hcov p hp
      exact ⟨i, ball (hd i).1 hi⟩
    · exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (costs (hd i).1 (hd i).2.2).2.1) hlt
    · exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (costs (hd i).1 (hd i).2.2).2.2) hlt

end Needle
