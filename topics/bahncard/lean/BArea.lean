import BBase

/-! Integration of distribution functions by lower sums. -/
noncomputable section
namespace Card
variable {f g F G : Fn} {a b x y z : ℝ}

structure Cumulative (f : Fn) : Prop where
  mono : Monotone f
  zero : ∀ t, t ≤ 0 → f t = 0

lemma Law.cum (h : Law f) : Cumulative f := ⟨h.mono,h.zero⟩

namespace Cumulative
lemma nn (h : Cumulative f) (t : ℝ) : 0 ≤ f t := by
  rw [← h.zero (min t 0) (min_le_right _ _)]
  exact h.mono (min_le_left _ _)

lemma pin (h : Cumulative f) (t : ℝ) : SumTo f t 0 := by
  rcases le_total t 0 with ht | ht
  · exact .start ht
  · simpa [h.zero 0 le_rfl] using SumTo.step (f := f) (.start (x := 0) le_rfl) ht

lemma bd (h : Cumulative f) (t : ℝ) : BddAbove {w | SumTo f t w} := by
  refine ⟨t*f t, ?_⟩
  intro z hz
  change SumTo f t z at hz
  induction hz with
  | @start u hu => simp [h.zero u hu]
  | @step x y z _ hxy ih =>
    rcases le_total x 0 with hx|hx
    · rw [h.zero x hx] at ih ⊢
      rcases le_total y 0 with hy|hy
      · rw [h.zero y hy]
        linarith
      · linarith [mul_nonneg hy (h.nn y)]
    · nlinarith [mul_le_mul_of_nonneg_left (h.mono hxy) (hx.trans hxy)]

lemma le (h : Cumulative f) (hz : SumTo f x z) : z ≤ area f x := le_csSup (h.bd _) hz

lemma ann (h : Cumulative f) (x : ℝ) : 0 ≤ area f x := h.le (h.pin x)

lemma lower (h : Cumulative f) (xy : x ≤ y) :
    area f x + (y-x)*f x ≤ area f y := by
  rw [← le_sub_iff_add_le]
  exact csSup_le (s := {w | SumTo f x w}) ⟨_, h.pin x⟩ fun _ hw =>
    le_sub_iff_add_le.mpr (h.le (.step hw xy))

lemma upper (h : Cumulative f) (xy : x ≤ y) :
    area f y ≤ area f x + (y-x)*f y := by
  apply csSup_le (s := {w | SumTo f y w}) ⟨_, h.pin y⟩
  intro z hz
  change SumTo f y z at hz
  induction hz with
  | @start u hu => exact add_nonneg (h.ann _) (mul_nonneg (sub_nonneg.mpr xy) (h.nn _))
  | @step u v w s uv ih =>
    rcases le_total x u with hxu|hxu
    · have h1 := ih hxu
      have h2 := mul_le_mul_of_nonneg_left (h.mono uv) (sub_nonneg.mpr xy)
      linarith
    · have h1 := h.le (SumTo.step s hxu)
      have h2 := mul_le_mul_of_nonneg_left (h.mono uv) (sub_nonneg.mpr xy)
      linarith

lemma area_mono (h : Cumulative f) : Monotone (area f) := by
  intro x y xy
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr xy) (h.nn x))).trans (h.lower xy)

lemma area_zero (h : Cumulative f) (x : ℝ) (hx : x ≤ 0) : area f x = 0 := by
  refine le_antisymm (csSup_le (s := {w | SumTo f x w}) ⟨_,h.pin x⟩ ?_) (h.ann x)
  intro z hz
  change SumTo f x z at hz
  induction hz with
  | start _ => exact le_rfl
  | @step u v _ _ uv ih =>
    rw [h.zero u (uv.trans hx),mul_zero,add_zero]
    exact ih (uv.trans hx)

end Cumulative

/-- Compare increments using endpoint bounds. On each short piece
the loss is at most mesh times the change in the common integrand. -/
lemma sandwich (h : a ≤ b) (f : Fn)
    (upper : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F y - F x ≤ (y-x)*f y)
    (lower : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y-x)*f x ≤ G y - G x)
    (mono : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x ≤ f y) :
    F b - F a ≤ G b - G a := by
  apply le_of_forall_pos_le_add
  intro ε he
  let d := ε/(f b-f a+1)
  have ab := mono _ _ le_rfl h le_rfl
  have hp : 0 < f b-f a+1 := by linarith
  have hd : 0 < d := div_pos he hp
  have hh : d*(f b-f a+1) = ε := div_mul_cancel₀ _ hp.ne'
  have cmp : F b-F a ≤ G b-G a+d*(f b-f a) := by
    apply pieces h (fun x y => F y-F x ≤ G y-G x+d*(f y-f x))
    · intro x y z _ _ _ _ p q
      linarith
    intro t _ _
    refine ⟨d/2,by linarith,?_⟩
    intro x y hx xy hy tx yt
    have hxy := mono x y hx xy hy
    have := mul_le_mul_of_nonneg_right (show y-x ≤ d by linarith) (sub_nonneg.mpr hxy)
    linarith [upper x y hx xy hy, lower x y hx xy hy]
  linarith

lemma inc_le (hf : Cumulative f) (hg : Cumulative g) (h : x ≤ y)
    (u : ℝ) (diff : ∀ t, x ≤ t → t ≤ y → f t ≤ g t + u) :
    area f y - area f x ≤ area g y - area g x + (y-x)*u := by
  have cmp : area f y - area f x ≤ (area g y + y*u) - (area g x + x*u) := by
    apply sandwich (F := area f) (G := fun t => area g t + t*u) h (fun t => g t+u)
    · intro i j _ ij jy
      linarith [hf.upper ij, mul_le_mul_of_nonneg_left (diff _ (by linarith) jy) (sub_nonneg.mpr ij)]
    · intro i j _ ij _
      linarith [hg.lower ij]
    · exact fun _ _ _ ij _ => add_le_add_left (hg.mono ij) _
  linarith

end Card
