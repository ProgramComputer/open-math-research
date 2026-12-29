import KGCall
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence

/-! Regularity of the finite-horizon values and a characterization of their limiting charges. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Bonus

def Good (f : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, x ≤ y → f x ≤ f y ∧ f y ≤ f x + L*(y-x)

variable {f : ℝ → ℝ}

lemma Good.mono (h : Good f) : Monotone f := by
  obtain ⟨_, _, hL⟩ := h
  exact fun x y hxy => (hL x y hxy).1

lemma diff_bound {L : ℝ} (hL : ∀ x y, x ≤ y → f x ≤ f y ∧ f y ≤ f x + L*(y-x))
    (x y : ℝ) : |f x - f y| ≤ L*|x-y| := by
  rcases le_total x y with h|h
  · obtain ⟨h₁,h₂⟩ := hL x y h
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · obtain ⟨h₁,h₂⟩ := hL y x h
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

lemma Good.cont (h : Good f) : Continuous f := by
  obtain ⟨L, h₀, hL⟩ := h
  refine LipschitzWith.continuous (K := ⟨L, h₀⟩) (lipschitzWith_iff_dist_le_mul.mpr ?_)
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  exact diff_bound hL x y

lemma Good.int (h : Good f) (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z => f (x+z)) (gaussianReal 0 v) := by
  have hc := h.cont
  obtain ⟨L, _, hL⟩ := h
  have hh := (integrable_const |f 0|).add ((affine_int v x).abs.const_mul L)
  refine hh.mono' (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have hb := diff_bound hL (x+z) 0
  rw [sub_zero] at hb
  change |f (x+z)| ≤ |f 0| + L*|x+z|
  linarith [abs_sub_abs_le_abs_sub (f (x+z)) (f 0)]

lemma Good.avg (h : Good f) (v : ℝ≥0) : Good (P v f) := by
  obtain ⟨L, h₀, hL⟩ := h
  have hi := Good.int (f := f) ⟨L,h₀,hL⟩ v
  refine ⟨L,h₀,fun x y hxy => ⟨integral_mono (hi x) (hi y)
    (fun z => (hL _ _ (add_le_add hxy (le_refl z))).1), ?_⟩⟩
  have hb := integral_mono (hi y) ((hi x).add (integrable_const (L*(y-x)))) (by
    intro z
    change f (y+z) ≤ f (x+z) + L*(y-x)
    have hh := (hL _ _ (add_le_add hxy (le_refl z))).2
    linarith)
  simp only [Pi.add_apply] at hb
  rw [integral_add (hi x) (integrable_const _)] at hb
  simpa [P] using hb

lemma Good.stop (h : Good f) {a : ℝ} (ha : 0 ≤ a) :
    Good (fun x => max (x + a*f x) 0) := by
  obtain ⟨L,h₀,hL⟩ := h
  refine ⟨1+a*L, by positivity, ?_⟩
  intro x y hxy
  obtain ⟨h₁,h₂⟩ := hL x y hxy
  refine ⟨max_le_max (add_le_add hxy (mul_le_mul_of_nonneg_left h₁ ha)) le_rfl,
    max_le ?_ ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₂ ha, le_max_left (x + a*f x) (0:ℝ)]
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (by positivity) (sub_nonneg.mpr hxy))

lemma good_zero : Good (fun _ => 0) := ⟨0, le_rfl, by simp⟩

lemma good_U (v : ℝ≥0) : Good (U v) := by
  have hh : Good (fun x => max x 0) := by simpa using good_zero.stop (a := 0) le_rfl
  exact hh.avg v

theorem limiting_charge (F : ℕ → ℝ → ℝ)
    (reg : ∀ t, Good (F t)) (nn : ∀ t x, 0 ≤ F t x)
    (aff : ∀ t x, x ≤ F t x)
    (grow : ∀ t x, F t x ≤ F (t+1) x)
    (stop : ∃ l, ∀ t, F t (-l) = 0) :
    ∃ b, IsBonus F b ∧ ∀ l : ℝ, b ≤ l ↔ ∀ t, F t (-l) = 0 := by
  obtain ⟨u, hu⟩ := stop
  let S (t : ℕ) := {l : ℝ | F t (-l) = 0}
  let a (t : ℕ) := sInf (S t)
  have hl (t : ℕ) : IsLeast (S t) (a t) := by
    have hc : IsClosed (S t) :=
      isClosed_eq ((reg t).cont.comp continuous_neg) continuous_const
    refine hc.isLeast_csInf ⟨u, hu t⟩ ⟨0, ?_⟩
    intro x hx
    change F t (-x) = 0 at hx
    linarith [aff t (-x)]
  have hm : Monotone a := by
    apply monotone_nat_of_le_succ
    intro t
    apply (hl t).2
    have he : F (t+1) (-a (t+1)) = 0 := (hl (t+1)).1
    exact le_antisymm ((grow _ _).trans he.le) (nn _ _)
  have hb : BddAbove (Set.range a) := by
    refine ⟨u, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (hl t).2 (hu t)
  refine ⟨⨆ t, a t, ⟨a,hl,tendsto_atTop_ciSup hm hb⟩, ?_⟩
  intro l
  constructor
  · intro h t
    have ha := (le_ciSup hb t).trans h
    have he : F t (-a t) = 0 := (hl t).1
    exact le_antisymm (((reg t).mono (neg_le_neg ha)).trans he.le) (nn _ _)
  · exact fun h => ciSup_le (fun t => (hl t).2 (h t))

end Bonus
