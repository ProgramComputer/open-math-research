import BScale

/-! Recover the competitive inequalities directly from bill distributions. -/
noncomputable section
namespace Card

variable {m : Market} {C T t a x y l : ℝ} {f : Fn}
def tail (m : Market) (f : Fn) (s : ℝ) := max 0 (f s - (1-m.p))
def loss (m : Market) (C T : ℝ) (f : Fn) (z : ℝ) :=
  max 0 (billCDF m C T f z - (1-m.p))
def offset (m : Market) (C T : ℝ) := C + m.b*T
def cost (m : Market) (f : Fn) (t a : ℝ) :=
  m.p*(1-a) + a*f t - area f t + area f (t-a) - area (tail m f) (t-1)
def drift (m : Market) (l : ℝ) := m.p*(1-m.b*l)
def limit (m : Market) (l : ℝ) := 1-m.b*m.p*l
def budget (m : Market) (l t : ℝ) :=
  m.p*l*min t 1 - drift m l*max 0 (t-1)

structure Cut (m : Market) (f : Fn) (t a : ℝ) : Prop where
  nn : 0 ≤ a
  le : a ≤ 1
  left : a < 1 → m.p ≤ f t-f (t-a)
  right : f t-f (t-a) ≤ m.p

lemma cum_tail (m : Market) (h : Cumulative f) : Cumulative (tail m f) := by
  refine ⟨fun _ _ xy => max_le_max le_rfl (sub_le_sub_right (h.mono xy) _), ?_⟩
  intro t ht
  exact max_eq_left (by rw [h.zero _ ht]; linarith [m.pl])

lemma cum_loss (m : Market) (hc : 0 < C) (ht : 0 < T) (h : Law f) :
    Cumulative (loss m C T f) := by
  refine ⟨?_,?_⟩
  · intro x y xy
    have h1 := h.mono (min_le_min (le_refl (time m C T))
      (show (x-m.b*T)/C-1 ≤ (y-m.b*T)/C-1 by
        linarith [div_le_div_of_nonneg_right (show x-m.b*T ≤ y-m.b*T by linarith) hc.le]))
    unfold loss billCDF
    apply max_le_max le_rfl
    split <;> split <;> linarith [h.top (time m C T)]
  · intro x hx
    have hu : (x-m.b*T)/C-1 ≤ 0 := by
      have : (x-m.b*T)/C ≤ 1 := (div_le_iff₀ hc).mpr (by nlinarith [mul_pos m.bp ht])
      linarith
    unfold loss billCDF
    rw [h.zero _ (le_trans (min_le_right _ _) hu), ite_eq_right (show ¬T ≤ x by linarith)]
    exact max_eq_left (by linarith [m.pl])

lemma time_pos (m : Market) (hc : 0 < C) (ht : 0 < T) : 0 < time m C T :=
  div_pos (mul_pos (sub_pos.mpr m.bl) ht) hc

lemma t_map (m : Market) (hc : 0 < C) (T : ℝ) :
    offset m C T + C*time m C T = T+C := by
  rw [time, mul_div_cancel₀ _ hc.ne', offset]
  ring

lemma law_map (m : Market) (hc : 0 < C) (T : ℝ) (f : Fn)
    (hx : x ≤ time m C T) :
    billCDF m C T f (offset m C T+C*x) =
    f x + if time m C T-1 ≤ x then 1-f (time m C T) else 0 := by
  have h1 : (offset m C T+C*x-m.b*T)/C - 1 = x := by
    unfold offset
    field_simp
    ring
  have h2 : T ≤ offset m C T+C*x ↔ time m C T-1 ≤ x := by
    conv_rhs => rw [← mul_le_mul_iff_right₀ hc]
    constructor <;> intro hh <;> linarith [t_map m hc T]
  simp only [billCDF,h1,min_eq_right hx,h2]

lemma below (m : Market) (hc : 0 < C) (ht : 0 < T) (hf : Law f) :
    area (loss m C T f) T = C*area (tail m f) (time m C T-1) := by
  let u := -1-m.b*T/C
  have h1 : u ≤ -1 := by
    unfold u
    linarith [div_pos (mul_pos m.bp ht) hc]
  have h2 : offset m C T + C*u = 0 := by
    unfold u offset
    field_simp
    ring
  have h3 : offset m C T + C*(time m C T-1) = T := by linarith [t_map m hc T]
  have cg := cum_tail m hf.cum
  have cf := cum_loss m hc ht hf
  have hh := area_scale (q := offset m C T) (u := 0) cf cg hc
    (show u ≤ time m C T-1 by linarith [time_pos m hc ht]) (by
      intro x _ hx
      rw [loss,law_map m hc _ _ (by linarith),ite_eq_right hx.not_ge,add_zero,add_zero]
      rfl)
  rw [h2,h3,cf.area_zero 0 le_rfl,cg.area_zero u (by linarith)] at hh
  linarith

lemma middle_zero (hc : 0 < C) (ht : 0 < T) (hf : Law f)
    (ha : Cut m f (time m C T) a) :
    area (loss m C T f) (offset m C T+C*(time m C T-a)) = area (loss m C T f) T := by
  have cf := cum_loss m hc ht hf
  have h3 : offset m C T + C*(time m C T-1) = T := by linarith [t_map m hc T]
  have cz : Cumulative (fun _ => 0) := ⟨fun _ _ _ => le_rfl,fun _ _ => rfl⟩
  have hh := area_scale (q := offset m C T) (u := 0) cf cz hc
    (show time m C T-1 ≤ time m C T-a by linarith [ha.le]) (by
      intro x hx hx'
      rw [loss,law_map m hc _ _ (by linarith [ha.nn]),ite_eq_left hx.le,add_zero]
      exact max_eq_left (by linarith [ha.left (by linarith),hf.mono hx'.le]))
  rw [h3] at hh
  have h4 := cz.area_mono (show time m C T-1 ≤ time m C T-a by linarith [ha.le])
  have h5 := cz.upper (show time m C T-1 ≤ time m C T-a by linarith [ha.le])
  linarith [mul_le_mul_of_nonneg_left h4 hc.le,mul_le_mul_of_nonneg_left h5 hc.le]

lemma upper_area (hc : 0 < C) (ht : 0 < T) (hf : Law f)
    (ha : Cut m f (time m C T) a) :
    area (loss m C T f) (T+C) = C*(m.p-cost m f (time m C T) a) := by
  have cf := cum_loss m hc ht hf
  have hh := area_scale (q := offset m C T) (u := m.p-f (time m C T)) cf hf.cum hc
    (show time m C T-a ≤ time m C T by linarith [ha.nn]) (by
      intro x hx hx'
      rw [loss,law_map m hc _ _ hx'.le,ite_eq_left (by linarith [ha.le]),
        max_eq_right (by linarith [hf.mono hx.le,ha.right])]
      ring)
  rw [t_map m hc T,middle_zero hc ht hf ha,below m hc ht hf] at hh
  unfold cost
  linarith

lemma risk_cost (hc : 0 < C) (ht : 0 < T) (hf : Law f)
    (ha : Cut m f (time m C T) a) :
    risk m C T f = T + C*cost m f (time m C T) a / m.p := by
  change T + C - area (loss m C T f) (T+C)/m.p = _
  rw [upper_area hc ht hf ha]
  have hp := m.pp
  field_simp
  ring

lemma bench (m : Market) (hc : 0 < C) (l T : ℝ) :
    ratio m l * min T (C+m.b*T) = T + C*budget m l (time m C T) / m.p := by
  have hp := m.pp
  have eq : C * time m C T = (1-m.b)*T := mul_div_cancel₀ _ hc.ne'
  unfold budget ratio drift
  rcases le_total T (C+m.b*T) with ht|ht
  · have h : time m C T ≤ 1 := (div_le_iff₀ hc).mpr (by linarith)
    rw [min_eq_left ht,min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    field_simp
    linarith [congrArg (· * l) eq]
  · have h : 1 ≤ time m C T := (le_div_iff₀ hc).mpr (by linarith)
    rw [min_eq_right ht,min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    field_simp
    linarith [congrArg (· * (1-m.b*l)) eq]

lemma meets_cost (hc : 0 < C) (hf : Law f) (ok : Meets m C f (ratio m l))
    (ht : 0 < t) (ha : Cut m f t a) : cost m f t a ≤ budget m l t := by
  let T := C*t/(1-m.b)
  have hd := sub_pos.mpr m.bl
  have hp : 0 < T := div_pos (mul_pos hc ht) hd
  have hq : time m C T = t := by
    unfold time T
    field_simp
  have hh := ok T hp
  rw [risk_cost hc hp hf (a := a) (m := m) (hq.symm ▸ ha),bench m hc l T,hq] at hh
  exact (mul_le_mul_iff_right₀ hc).mp
    ((div_le_div_iff_of_pos_right m.pp).mp (le_of_add_le_add_left hh))

end Card
