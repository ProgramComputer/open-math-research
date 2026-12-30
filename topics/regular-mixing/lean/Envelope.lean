import Support

noncomputable section
namespace Mixing
open Finset

variable {f : Score} {u v : ℝ}

def heights (f : Score) := {v | Feas f 0 v}
def gain (f : Score) := sInf (heights f)

lemma gain_le (hb : BddBelow (heights f)) (hv : Feas f 0 v) : gain f ≤ v :=
  csInf_le hb hv

lemma Feas.top (hf : Feas f u v) (hu : 0 ≤ u) : Feas f 0 (u+v) := by
  obtain ⟨B, h⟩ := hf
  refine ⟨B, fun w n => ?_⟩
  linarith [h w n, mul_le_mul_of_nonneg_left (X_le w n) hu]

lemma Feas.flat (hf : Feas f u v) (hu : u ≤ 0) : Feas f 0 v := by
  obtain ⟨B, h⟩ := hf
  refine ⟨B, fun w n => ?_⟩
  linarith [h w n, mul_nonpos_of_nonpos_of_nonneg hu (X_nn w n)]

lemma crossing (hb : BddBelow (heights f)) {s r : ℝ}
    (h1 : Feas f u v) (hu : 0 < u) (h2 : Feas f s r) (hs : s < 0) :
    (gain f - v)/u ≤ (gain f - r)/s := by
  have hp : 0 < u-s := by linarith
  have hc : Feas f 0 ((u*r-s*v)/(u-s)) := by
    obtain ⟨B, h⟩ := h1
    obtain ⟨C, j⟩ := h2
    refine ⟨(u*C-s*B)/(u-s), fun w n => ?_⟩
    have p := mul_le_mul_of_nonneg_left (h w n) (neg_nonneg.mpr hs.le)
    have q := mul_le_mul_of_nonneg_left (j w n) hu.le
    field_simp
    linarith
  have hg := (le_div_iff₀ hp).mp (gain_le hb hc)
  rw [div_le_iff₀ hu, div_mul_eq_mul_div, le_div_iff_of_neg hs]
  linarith

/-- One frequency lies above the optimum on every affine majorant. -/
lemma envelope (hb : BddBelow (heights f)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ u v, Feas f u v → gain f ≤ u*t+v := by
  let L := {x : ℝ | x = 0 ∨ ∃ u v, Feas f u v ∧ 0 < u ∧ x = (gain f - v)/u}
  have hz : 0 ∈ L := Or.inl rfl
  have hn : L.Nonempty := ⟨0, hz⟩
  have hu : ∀ x ∈ L, x ≤ 1 := by
    rintro x (rfl | ⟨u, v, hf, hu, rfl⟩)
    · exact zero_le_one
    · rw [div_le_iff₀ hu]
      linarith [gain_le hb (hf.top hu.le)]
  have hbb : BddAbove L := ⟨1, hu⟩
  refine ⟨sSup L, le_csSup hbb hz, csSup_le hn hu, fun u v hf => ?_⟩
  rcases lt_trichotomy 0 u with h|h|h
  · have hn' : (gain f - v)/u ∈ L := Or.inr ⟨u, v, hf, h, rfl⟩
    linarith [(div_le_iff₀ h).mp (le_csSup hbb hn')]
  · subst u
    simpa using gain_le hb hf
  · have hle : sSup L ≤ (gain f - v)/u := by
      apply csSup_le hn
      rintro x (rfl | ⟨s, r, hs, hp, rfl⟩)
      · rw [le_div_iff_of_neg h]
        linarith [gain_le hb (hf.flat h.le)]
      · exact crossing hb hs hp hf h
    linarith [(le_div_iff_of_neg h).mp hle]

lemma wins_of_tight (hh : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tight t f) : Wins f Mechanical := by
  obtain ⟨s, r, h, B, hl⟩ := hh 0 le_rfl zero_le_one 1 zero_lt_one
  have hne : (heights f).Nonempty := by
    rcases le_total 0 s with hp | hp
    · exact ⟨s+r, h.top hp⟩
    · exact ⟨r, h.flat hp⟩
  have hb : BddBelow (heights f) := by
    refine ⟨r-1, ?_⟩
    intro v hv
    obtain ⟨C, hc⟩ := (show Feas f 0 v from hv)
    by_contra! hv'
    have hp : 0 < r-1-v := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((B+C)/(r-1-v))
    linarith [(div_lt_iff₀ hp).mp hn, hc (mech 0) n, hl n]
  obtain ⟨t, ht, ht', hG⟩ := envelope hb
  refine ⟨mech t, gain f, ⟨t, ht, ht', rfl⟩, fun ε hε => ?_⟩
  obtain ⟨u, v, hf, D, hd⟩ := hh t ht ht' ε hε
  have high : sInf (heights f) < gain f + ε := lt_add_of_pos_right _ hε
  obtain ⟨y, hy, hy'⟩ := exists_lt_of_csInf_lt hne high
  obtain ⟨E, he⟩ := (show Feas f 0 y from hy)
  refine ⟨max D E, fun n => ?_⟩
  constructor
  · linarith [hd n, le_max_left D E, mul_le_mul_of_nonneg_left (hG u v hf)
      (Nat.cast_nonneg (α := ℝ) n)]
  · intro w
    linarith [he w n, le_max_right D E, mul_le_mul_of_nonneg_left hy'.le
      (Nat.cast_nonneg (α := ℝ) n)]

end Mixing
end
