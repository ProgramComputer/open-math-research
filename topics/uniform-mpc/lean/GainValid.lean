import GainRequirements
import Mathlib.Tactic.Linarith

/-! Verification of the scalar regulation and observation assumptions.
Only invariance, regulation, interiority and stability use the signal domain.
In particular the observer estimates may leave that domain. -/
namespace Gain.Example

private theorem signal_on_domain {w : ℝ} (hw : w ∈ domain) : signal w = w :=
  max_eq_left (by linarith only [hw.2])

private theorem ref_on_domain {w : ℝ} (hw : w ∈ domain) : ref w = w := by
  rw [ref, min_eq_left hw.2, max_eq_right hw.1]

private theorem ref_lip (w v : ℝ) : |ref w - ref v| ≤ |w-v| := by
  unfold ref
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simpa only [sub_self, abs_zero] using abs_nonneg (w-v)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
    simpa only [sub_self, abs_zero] using abs_nonneg (w-v)

private theorem signal_split (w : ℝ) : signal w = (3*w + |w|)/2 := by
  rcases le_total w 0 with hw | hw
  · rw [signal, max_eq_left (by linarith only [hw]), abs_of_nonpos hw]
    ring
  · rw [signal, max_eq_right (by linarith only [hw]), abs_of_nonneg hw]
    ring

/-- The gain cancels the linear part of the signal. The remaining absolute
value term is nonexpansive before multiplication by one half. -/
private theorem decay_bound (x z : State) (u : Input) (η : ℝ) :
    store (step x u) (observe x z u η) ≤ store x z / 2 + 9 * η^2 := by
  have h : (|x.2| - |z.2|)^2 ≤ (x.2 - z.2)^2 :=
    sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)
  simp only [store, observe, step, fp, output, signal_split]
  linarith only [h, sq_nonneg ((|x.2| - |z.2|) - 3 * (x.1 - z.1 + η)),
    sq_nonneg (x.1 - z.1 - η)]

private theorem correction_bound (x z : State) (u : Input) (η : ℝ) :
    err (observe x z u η) (step z u) ≤ (27/4) * store x z + (27/4) * η^2 := by
  simp only [err, observe, step, output, store]
  linarith only [sq_nonneg (x.1 - z.1 + (x.2 - z.2)), sq_nonneg (x.1 - z.1 - η),
    sq_nonneg (x.2 - z.2 + η), sq_nonneg (x.1 - z.1)]

private theorem ref_cont : Continuous ref :=
  continuous_const.max (continuous_id.min continuous_const)

theorem valid : ValidData where
  compactW := isCompact_Icc
  compactU := isCompact_Icc
  signalCont := continuous_id.max (continuous_id.const_mul 2)
  fpCont := (continuous_fst.div_const 2).add continuous_snd
  outputCont := continuous_fst.sub continuous_snd
  refCont := ref_cont
  feedCont := ref_cont.div_const 2
  feedbackCont := continuous_id
  VCont := (continuous_fst.sub continuous_snd).pow 2
  VwCont := (continuous_fst.sub continuous_snd).abs
  storeCont :=
    (((continuous_fst.fst.sub continuous_snd.fst).pow 2).const_mul 36).add
      ((continuous_fst.snd.sub continuous_snd.snd).pow 2)
  invariant w hw := by rw [signal_on_domain hw]; exact hw
  interior w hw := by
    rw [feed, ref_on_domain hw]
    constructor <;> linarith only [hw.1, hw.2]
  regulator w hw := by
    rw [signal_on_domain hw, feed, ref_on_domain hw]
    simp only [fp, output, sub_self, and_true]
    ring
  signalBounds w v := by simp [Vw]
  stable w hw v hv := by rw [signal_on_domain hw, signal_on_domain hv]
  quadratic p z := (sq_abs (p-z)).symm
  increment p z u := by
    unfold fp V
    exact le_of_eq (by ring)
  detect p z u v w := by
    simp only [V, fp, output]
    linarith only [sq_nonneg ((p-z)/2 - (u-v)), sq_nonneg (p-z)]
  signalLip w v := by
    unfold signal
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · linarith only [abs_nonneg (w-v)]
    · rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refLip := ref_lip
  feedLip w v := by
    rw [feed, feed, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [ref_lip w v]
  fpLip p z u v := by
    rw [show fp p u - fp z v = (p-z)/2 + (u-v) by unfold fp; ring]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  outputLip x z := by
    unfold output err
    linarith only [sq_nonneg (x.1 - z.1 + (x.2 - z.2))]
  rootSpec p z r := by
    constructor
    · rintro ⟨hr, hs⟩
      exact (sq_eq_sq₀ hr (abs_nonneg _)).mp (hs.trans (sq_abs (p-z)).symm)
    · rintro rfl
      exact ⟨abs_nonneg _, sq_abs _⟩
  rootCont := (continuous_fst.sub continuous_snd).abs
  rootLip p z q := by
    apply (abs_abs_sub_abs_le_abs_sub (p-q) (z-q)).trans
    rw [sub_sub_sub_cancel_right]
  bounds x z := by
    unfold err store
    constructor <;> linarith only [sq_nonneg (x.1 - z.1), sq_nonneg (x.2 - z.2)]
  decay := decay_bound
  correction := correction_bound

end Gain.Example
