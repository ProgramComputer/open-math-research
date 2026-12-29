import Sign
import Ramp

noncomputable section
namespace Tilt
open Real

theorem unit_coordinates {p q : ℝ} (h : region p q) :
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ (p = 0 ↔ q = 0) ∧ (p = 1 ↔ q = 1) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hp,hp',hq,hq',_⟩
  · simp
  · simp
  · exact ⟨hp.le,hp'.le,hq.le,hq'.le,iff_of_false hp.ne' hq.ne',iff_of_false hp'.ne hq'.ne⟩

theorem valid_zero (d : ℝ) : Valid 0 d := by
  intro a s ha has he
  have hp := ha.trans has
  have h := div_pos (sub_pos.mpr ((J_lt_one ha).trans (X_gt_one hp))) hp
  exact False.elim (h.ne he)

theorem valid_one (d : ℝ) : Valid 1 d := by
  intro a s ha has he
  exact False.elim ((absc_lt ha.le has).ne he.symm)

theorem ready_point {p q : ℝ} (h : region p q) :
    Ready |1-p-q| |p-q| := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hp,hp',hq,hq',h₁,h₂,h₃⟩
  · norm_num
    exact ⟨zero_le_one, le_rfl, le_rfl, fun _ => rfl, by norm_num, valid_one 0⟩
  · norm_num
    exact ⟨zero_le_one, le_rfl, le_rfl, fun _ => rfl, by norm_num, valid_one 0⟩
  have hm : |1 - p - q| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨abs_nonneg _,hm.le,abs_nonneg _,fun he => False.elim (hm.ne he),?_,?_⟩
  · intro he
    rw [abs_eq_zero] at he
    rw [sq_abs]
    exact h₃ (by linarith)
  rcases lt_trichotomy (p+q) 1 with hl|he|hr
  · rw [abs_of_pos (show 0 < 1 - p - q by linarith)]
    exact (interval_iff hp hp' hq hq' hl).mp (h₁ hl)
  · rw [show 1 - p - q = 0 by linarith, abs_zero]
    exact valid_zero _
  · have hv := (interval_iff (sub_pos.mpr hp') (sub_lt_self _ hp)
      (sub_pos.mpr hq') (sub_lt_self _ hq) (by linarith)).mp (h₂ hr)
    rw [show 1 - (1-p) - (1-q) = -(1-p-q) by ring,
      show 1-p-(1-q) = -(p-q) by ring, abs_neg] at hv
    rw [abs_of_neg (show 1-p-q < 0 by linarith)]
    exact hv

theorem Ready.cap {m d : ℝ} (h : Ready m d) : 3 * d ^ 2 ≤ 1 := by
  rcases h.nonneg.eq_or_lt with he|hp
  · exact h.center he.symm
  exact (h.cap_lt hp).le

theorem cap_mix {p q u v t : ℝ} (h : Ready |1-p-q| |p-q|)
    (j : Ready |1-u-v| |u-v|) (hne : p ≠ u ∨ q ≠ v)
    (ht : 0 < t) (ht' : t < 1) :
    3 * ((1-t)*p + t*u - ((1-t)*q + t*v))^2 < 1 := by
  have a := h.cap
  have b := j.cap
  rw [sq_abs] at a b
  by_cases he : p-q = u-v
  · rw [show (1-t)*p + t*u - ((1-t)*q + t*v) = p-q by
      linarith only [congrArg (fun z => t*z) he]]
    by_cases hm : 1-p-q = 0
    · have hn : 1-u-v ≠ 0 := by
        intro hu
        rcases hne with hne|hne <;> exact hne (by linarith)
      have hw := j.cap_lt (abs_pos.mpr hn)
      rw [sq_abs, ← he] at hw
      exact hw
    have hw := h.cap_lt (abs_pos.mpr hm)
    rw [sq_abs] at hw
    exact hw
  have hr := sub_pos.mpr ht'
  have hd := mul_pos (mul_pos ht hr) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
  linarith only [mul_le_mul_of_nonneg_left a hr.le, mul_le_mul_of_nonneg_left b ht.le, hd]

theorem mix_unit {p u t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (ht : 0 < t) (ht' : t < 1)
    (h0 : p = 0 → u = 0 → False) (h1 : p = 1 → u = 1 → False) :
    0 < (1-t)*p + t*u ∧ (1-t)*p + t*u < 1 := by
  have hr := sub_pos.mpr ht'
  constructor
  · rcases hp.eq_or_lt with he|he
    · have h := lt_of_le_of_ne hu (fun he' => h0 he.symm he'.symm)
      exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le hp) (mul_pos ht h)
    exact add_pos_of_pos_of_nonneg (mul_pos hr he) (mul_nonneg ht.le hu)
  · rcases hp'.eq_or_lt with he|he
    · have h := lt_of_le_of_ne hu' (h1 he)
      linarith only [mul_lt_mul_of_pos_left h ht, mul_le_mul_of_nonneg_left hp' hr.le]
    linarith only [mul_lt_mul_of_pos_left he hr, mul_le_mul_of_nonneg_left hu' ht.le]

theorem mix_open {p q u v t : ℝ} (h : region p q) (j : region u v)
    (hne : p ≠ u ∨ q ≠ v) (ht : 0 < t) (ht' : t < 1) :
    (0 < (1-t)*p + t*u ∧ (1-t)*p + t*u < 1) ∧
    (0 < (1-t)*q + t*v ∧ (1-t)*q + t*v < 1) := by
  obtain ⟨hp,hp',hq,hq',e0,e1⟩ := unit_coordinates h
  obtain ⟨hu,hu',hv,hv',f0,f1⟩ := unit_coordinates j
  have hh : p = u → q = v → False := by
    intro h1 h2
    exact hne.elim (fun n => n h1) (fun n => n h2)
  exact ⟨mix_unit hp hp' hu hu' ht ht'
    (fun a b => hh (a.trans b.symm) ((e0.mp a).trans (f0.mp b).symm))
    (fun a b => hh (a.trans b.symm) ((e1.mp a).trans (f1.mp b).symm)),
    mix_unit hq hq' hv hv' ht ht'
    (fun a b => hh ((e0.mpr a).trans (f0.mpr b).symm) (a.trans b.symm))
    (fun a b => hh ((e1.mpr a).trans (f1.mpr b).symm) (a.trans b.symm))⟩

theorem mix_abs {t : ℝ} (ht : 0 < t) (ht' : t < 1) (a b : ℝ) :
    |(1-t)*a + t*b| ≤ (1-t)*|a| + t*|b| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (sub_pos.mpr ht')]

end Tilt
end
