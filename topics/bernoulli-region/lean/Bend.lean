import TiltInverse
import Ratio

noncomputable section
namespace Tilt
open Real Set

def gap (r a : ℝ) := X (along r a) - X a

def bend (r a : ℝ) := 1 + ((1 + 1 / L a) / C a) * gap r a

def weight (r a : ℝ) := sqrt (1 - r) * (bend r a / (bend r a - r))

variable {r a b : ℝ}

theorem Rate.gap_pos (hr : Rate r) (ha : 0 < a) : 0 < gap r a :=
  sub_pos.mpr (X_mono ha.le (hr.along_pos ha.le).le (hr.after ha.le))

theorem Rate.gap_anti (hr : Rate r) : StrictAntiOn (gap r) (Ioi (0 : ℝ)) := by
  have hd (u : ℝ) (hu : 0 < u) :=
    ((derivX (hr.along_pos hu.le)).comp u (hr.along_deriv hu)).sub (derivX hu)
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · intro u hu
    exact (hd u hu).continuousAt.continuousWithinAt
  intro u hu
  rw [isOpen_Ioi.interior_eq, mem_Ioi] at hu
  have hs := hr.along_pos hu.le
  have hl := L_pos hu
  have hls := L_pos hs
  have he : ∀ t : ℝ, 0 < t →
      (X t - Q t) / t = L t * (1 + (1 - Q t) / (X t - 1)) := by
    intro t ht
    have hp := L_pos ht
    rw [X]
    simp only [add_sub_cancel_left]
    field_simp
    ring
  change deriv (X ∘ along r - X) u < 0
  rw [(hd u hu).deriv, he _ hs, he _ hu]
  have hp : (1 - Q (along r u)) / (X (along r u) - 1) < (1 - Q u) / (X u - 1) :=
    ratio_anti hu hs (hr.after hu.le)
  have h' : L (along r u) * (1 + (1 - Q (along r u)) / (X (along r u) - 1)) *
      (L u / L (along r u)) = L u * (1 + (1 - Q (along r u)) / (X (along r u) - 1)) := by
    rw [mul_comm (L (along r u)), mul_assoc, mul_div_cancel₀ _ hls.ne', mul_comm]
  rw [h', sub_neg]
  apply mul_lt_mul_of_pos_left _ hl
  linarith only [hp]

theorem C_pos (ha : 0 < a) : 0 < C a :=
  add_pos (zero_lt_one.trans (X_gt_one ha)) ha

theorem Rate.bend_gt (hr : Rate r) (ha : 0 < a) : 1 < bend r a := by
  have hl := L_pos ha
  have hc := C_pos ha
  exact lt_add_of_pos_right 1 (mul_pos (by positivity) (hr.gap_pos ha))

theorem Rate.bend_anti (hr : Rate r) (ha : 0 < a) (hab : a < b) : bend r b < bend r a := by
  have hb := ha.trans hab
  have hl := L_mono ha.le hb.le hab
  have hc : C a < C b := add_lt_add (X_mono ha.le hb.le hab) hab
  have hf : (1 + 1 / L b) / C b < (1 + 1 / L a) / C a := by
    have hp := L_pos ha
    have hq := L_pos hb
    have hk := C_pos ha
    exact (div_lt_div_of_pos_left (by positivity) hk hc).trans
      (div_lt_div_of_pos_right (by linarith [one_div_lt_one_div_of_lt hp hl]) hk)
  have hp := L_pos ha
  have hk := C_pos ha
  have h₁ := mul_lt_mul_of_pos_right hf (hr.gap_pos hb)
  have h₂ := mul_lt_mul_of_pos_left (hr.gap_anti ha hb hab)
    (show 0 < (1 + 1 / L a) / C a by positivity)
  unfold bend
  linarith only [h₁, h₂]

theorem Rate.weight_gt (hr : Rate r) (ha : 0 < a) : sqrt (1 - r) < weight r a := by
  have hs := sqrt_pos_of_pos (sub_pos.mpr hr.lt)
  have hx := hr.lt.trans (hr.bend_gt ha)
  exact lt_mul_of_one_lt_right hs ((one_lt_div (sub_pos.mpr hx)).mpr (sub_lt_self _ hr.pos))

theorem Rate.weight_mono (hr : Rate r) (ha : 0 < a) (hab : a < b) :
    weight r a < weight r b := by
  have hb := ha.trans hab
  apply mul_lt_mul_of_pos_left _ (sqrt_pos_of_pos (sub_pos.mpr hr.lt))
  rw [div_lt_div_iff₀ (sub_pos.mpr (hr.lt.trans (hr.bend_gt ha)))
    (sub_pos.mpr (hr.lt.trans (hr.bend_gt hb)))]
  linarith only [mul_lt_mul_of_pos_right (hr.bend_anti ha hab) hr.pos]

end Tilt
end
