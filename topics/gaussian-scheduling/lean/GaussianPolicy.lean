import GaussianClaim

/-! Encode the missing sign using the packet index on a small square. -/
noncomputable section
open MeasureTheory Set

namespace Sensor

def side (x : ℝ) : ℝ := if x < 0 then -1 else 1
def segment : Set ℝ := Icc (-(1/4 : ℝ)) (1/4)
def box : Set (ℝ × ℝ) := segment ×ˢ segment
lemma memSegment (x : ℝ) : x ∈ segment ↔ |x| ≤ 1/4 := abs_le.symm

lemma boxMeas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc

def send (z : ℝ × ℝ) : Bool :=
  if |z.1| ≤ 1/4 ∧ |z.2| ≤ 1/4 then
    if side z.1 = side z.2 then true else false
  else maxSchedule z

def readPacket (p : Bool × ℝ) : ℝ × ℝ :=
  if |p.2| ≤ 1/4 then
    if p.1 then (p.2, side p.2 * (1/8)) else (-side p.2 * (1/8), p.2)
  else meanEstimate p

lemma sideMeas : Measurable side :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma absMeas : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable

lemma maxMeas : Measurable maxSchedule :=
  Measurable.ite (measurableSet_le (absMeas.comp measurable_snd) (absMeas.comp measurable_fst))
    measurable_const measurable_const

lemma sendMeas : Measurable send := by
  unfold send
  refine Measurable.ite ((measurableSet_le (absMeas.comp measurable_fst) measurable_const).inter
    (measurableSet_le (absMeas.comp measurable_snd) measurable_const)) ?_ maxMeas
  exact Measurable.ite (measurableSet_eq_fun (sideMeas.comp measurable_fst)
    (sideMeas.comp measurable_snd)) measurable_const measurable_const

lemma meanMeas : Measurable meanEstimate :=
  Measurable.ite (measurable_fst (measurableSet_singleton true))
    (measurable_snd.prodMk measurable_const) (measurable_const.prodMk measurable_snd)

lemma readMeas : Measurable readPacket := by
  unfold readPacket
  refine Measurable.ite (measurableSet_le (absMeas.comp measurable_snd) measurable_const) ?_ meanMeas
  have h : Measurable (fun p : Bool × ℝ => side p.2) := sideMeas.comp measurable_snd
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    (measurable_snd.prodMk (h.mul measurable_const))
    ((h.neg.mul measurable_const).prodMk measurable_snd)

lemma outside (z : ℝ × ℝ) (hz : z ∉ box) :
    loss send readPacket z = loss maxSchedule meanEstimate z := by
  have hn : ¬ (|z.1| ≤ 1/4 ∧ |z.2| ≤ 1/4) :=
    fun h => hz ⟨(memSegment _).mpr h.1, (memSegment _).mpr h.2⟩
  have hs : send z = maxSchedule z := ite_eq_right hn
  have ht : ¬ |(packet maxSchedule z).2| ≤ 1/4 := by
    by_cases h : |z.1| ≥ |z.2|
    · simp only [packet, maxSchedule, ite_eq_left h, ↓reduceIte]
      exact fun h₁ => hn ⟨h₁, le_trans h h₁⟩
    · simp only [packet, maxSchedule, ite_eq_right h, Bool.false_eq_true, ↓reduceIte]
      exact fun h₂ => hn ⟨le_trans (le_of_not_ge h) h₂, h₂⟩
  have hp : packet send z = packet maxSchedule z := by simp only [packet, hs]
  simp only [loss, hp, readPacket, ite_eq_right ht]

def err (x : ℝ) := (|x| - 1/8)^2

lemma errSign (x : ℝ) : (x - side x * (1/8))^2 = err x := by
  by_cases h : x < 0
  · rw [err, abs_of_neg h, side, ite_eq_left h]
    ring
  · rw [err, abs_of_nonneg (le_of_not_gt h), side, ite_eq_right h, one_mul]

lemma inside (x y : ℝ) (hx : x ∈ segment) (hy : y ∈ segment) :
    loss send readPacket (x,y) = if side x = side y then err y else err x := by
  have h₁ := (memSegment x).mp hx
  have h₂ := (memSegment y).mp hy
  by_cases h : side x = side y
  · simp only [loss, packet, send, h₁, h₂, and_self, ↓reduceIte, h, readPacket,
      sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, errSign]
  · have hs : -side y = side x := by
      unfold side at h ⊢
      split_ifs at h ⊢ <;> norm_num at *
    simp only [loss, packet, send, h₁, h₂, and_self, ↓reduceIte, h, Bool.false_eq_true,
      readPacket, hs, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, errSign]

lemma maxLoss (z : ℝ × ℝ) :
    loss maxSchedule meanEstimate z = min (z.1^2) (z.2^2) := by
  by_cases h : |z.1| ≥ |z.2|
  · have hp : z.2^2 ≤ z.1^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    simp [loss, packet, meanEstimate, maxSchedule, h, min_eq_right hp]
  · have hp : z.1^2 ≤ z.2^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) 2
    simp [loss, packet, meanEstimate, maxSchedule, h, min_eq_left hp]

end Sensor
