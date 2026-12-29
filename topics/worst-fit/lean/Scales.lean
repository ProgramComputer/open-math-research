import Loads

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

/-- Slopes are stored with the scale to keep the estimates division-free. -/
structure Scale where
  t : ℝ
  lo : 1/2 < t
  hi : t < 2/3
  r : ℝ
  eqn : r * (2*t-1) = 1

def scale (h : 1/2 < t) (k : t < 2/3) : Scale :=
  ⟨t,h,k,1/(2*t-1),div_mul_cancel₀ _ (by linarith)⟩

variable {a d : Scale}
theorem Scale.fast (a : Scale) : 3 ≤ a.r := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*a.t-1 by linarith [a.lo])
  rw [a.eqn]
  linarith [a.hi]

theorem Scale.pos (a : Scale) : 0 < a.r := by linarith [a.fast]

theorem Scale.rev (h : d.t ≤ a.t) : a.r ≤ d.r := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*d.t-1 by linarith [d.lo])
  calc
    _ ≤ a.r * (2*a.t-1) := mul_le_mul_of_nonneg_left (by linarith) a.pos.le
    _ = _ := by rw [a.eqn,d.eqn]

def lin (a : Scale) (v : ℝ) := 1/2 + a.r * (v-1/2)
def clip (v : ℝ) := min 1 (max 0 v)
def F (a : Scale) (v : ℝ) := clip (lin a v)

theorem clip_mono (h : u ≤ v) : clip u ≤ clip v :=
  min_le_min le_rfl (max_le_max le_rfl h)

theorem nonnegF (a : Scale) (u : ℝ) : 0 ≤ F a u :=
  le_min (by norm_num) (le_max_left ..)
theorem le_oneF (a : Scale) (u : ℝ) : F a u ≤ 1 := min_le_left ..

theorem lin_mono (a : Scale) (h : u ≤ v) : lin a u ≤ lin a v :=
  add_le_add_right (mul_le_mul_of_nonneg_left (show u-1/2 ≤ v-1/2 by linarith) a.pos.le) _

theorem monoF (a : Scale) (h : u ≤ v) : F a u ≤ F a v := clip_mono (lin_mono a h)

theorem left_lin (a : Scale) : lin a (1-a.t) = 0 := by
  unfold lin
  linarith [a.eqn]
theorem right_lin (a : Scale) : lin a a.t = 1 := by
  unfold lin
  linarith [a.eqn]

theorem lowF (h : u ≤ 1-a.t) : F a u = 0 := by
  have hh := lin_mono a h
  rw [left_lin] at hh
  unfold F clip
  rw [max_eq_left hh, min_eq_right (by norm_num : (0:ℝ) ≤ 1)]

theorem highF (h : a.t ≤ u) : F a u = 1 := by
  have hh := lin_mono a h
  rw [right_lin] at hh
  exact min_eq_left (hh.trans (le_max_right ..))

theorem midF (l : 1-a.t ≤ u) (h : u ≤ a.t) : F a u = lin a u := by
  have p := lin_mono a l
  have q := lin_mono a h
  rw [left_lin] at p
  rw [right_lin] at q
  unfold F clip
  rw [max_eq_right p,min_eq_right q]

theorem belowF (h : u < a.t) : F a u < 1 := by
  have p : lin a u < lin a a.t := by
    unfold lin
    exact add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) a.pos) _
  rw [right_lin] at p
  exact lt_of_le_of_lt (min_le_right ..) (max_lt (by norm_num) p)

theorem increaseF (h : d.t ≤ a.t) (hu : 1/2 ≤ u) : F a u ≤ F d u :=
  clip_mono (add_le_add_right (mul_le_mul_of_nonneg_right
    (Scale.rev h) (sub_nonneg.mpr hu)) _)
theorem decreaseF (h : d.t ≤ a.t) (hu : u ≤ 1/2) : F d u ≤ F a u :=
  clip_mono (add_le_add_right (mul_le_mul_of_nonpos_right
    (Scale.rev h) (sub_nonpos.mpr hu)) _)

theorem deltaF (a : Scale) (v : ℝ) (hx : 0 < x) :
    F a (v+x) ≤ F a v + a.r*x := by
  have e : lin a (v+x) = lin a v + a.r*x := by unfold lin; ring
  have h := mul_pos a.pos hx
  unfold F clip
  rw [e]
  by_cases k : 1 ≤ max 0 (lin a v)
  · rw [min_eq_left k]
    exact (min_le_left ..).trans (by linarith)
  rw [min_eq_right (le_of_not_ge k)]
  exact (min_le_right ..).trans (max_le (by linarith [le_max_left (0:ℝ) (lin a v)])
    (by linarith [le_max_right (0:ℝ) (lin a v)]))

end WorstFit
end
