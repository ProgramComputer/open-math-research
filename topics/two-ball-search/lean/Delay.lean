import Basic

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

namespace Delay

private theorem box_le_total (hp : Pos s c) (hi : i ∈ s) : c i ≤ D c s :=
  single_le_sum (f := c) (fun j hj => (hp j hj).le) hi

private theorem second (hp : Pos s c) {z : ℝ} (hz : ∀ j ∈ s, c j ≤ z) :
    Q c s ≤ z * D c s := by
  rw [Q, D, mul_sum]
  exact sum_le_sum fun i hi => (sq (c i)).le.trans
    (mul_le_mul_of_nonneg_right (hz _ hi) (hp _ hi).le)

private theorem third {z : ℝ} (hz : ∀ j ∈ s, c j ≤ z) :
    R c s ≤ z * Q c s := by
  rw [R, Q, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [show (c i)^3 = c i * (c i)^2 by ring]
  exact mul_le_mul_of_nonneg_right (hz _ hi) (sq_nonneg _)

/-- A moment bound from the squares of the differences between each
cost and the total cost. -/
private theorem moments (s : Finset ℕ) (c : ℕ → ℝ) :
    2 * D c s * R c s ≤ (D c s)^2 * Q c s + (Q c s)^2 := by
  have h : ∀ i ∈ s, (c i)^2 ≤ Q c s :=
    fun _ hi => single_le_sum (f := fun j => (c j)^2) (fun j _ => sq_nonneg _) hi
  rw [sq (Q c s), R, Q, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have e : 2 * D c s * c i ≤ (D c s)^2 + Q c s := by
    linarith only [h i hi, sq_nonneg (D c s - c i)]
  change 2 * D c s * (c i)^3 ≤ (D c s)^2 * (c i)^2 + Q c s * (c i)^2
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (c i))]

/-- The top block has total cost b, pair weight w and moments q, r.
The entire old game has total cost d and second moment k. -/
private theorem old_mean {d b k q r w m z : ℝ}
    (hb : 0 < b) (hbd : b ≤ d) (hw : 0 < w)
    (hk : k ≤ z * d) (hqb : q ≤ b^2) (hq : q ≤ z * b)
    (hr : r ≤ z * q) (hm : 2 * b * r ≤ b^2 * q + q^2)
    (hwdef : w = b * d - (b^2 - q) / 2)
    (hmean : m * w = b * (d^2 / 2 - b^2 / 6) + (d - b/2) * q + b * k / 2 + 2 * r / 3) :
    4 * m ≤ 2*d + 2*(k/d) + b + q/b + 2*z := by
  have hd := lt_of_lt_of_le hb hbd
  have hk' : 0 ≤ z - k/d := sub_nonneg.mpr ((div_le_iff₀ hd).mpr hk)
  have hsum : 0 ≤ 6*b * ((2*d + 2*(k/d) + b + q/b + 2*z) * w - 4 * (m*w)) := by
    rw [hmean,hwdef]
    have h₁ := sq_nonneg (b^2 - q)
    have h₂ := sub_nonneg.mpr hm
    have h₃ := mul_nonneg hb.le (sub_nonneg.mpr hr)
    have h₄ := mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hbd)) (sub_nonneg.mpr hq)
    have h₅ := mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hqb)) hk'
    refine le_trans (b := (b^2-q)^2 + 2*(b^2*q + q^2 - 2*b*r) + 12*b*(z*q-r) +
        12*b*(d-b)*(z*b-q) + 6*b*(b^2-q)*(z-k/d)) ?_ ?_
    · linarith only [h₁,h₂,h₃,h₄,h₅]
    apply le_of_eq
    field_simp
    ring
  have hdiff := nonneg_of_mul_nonneg_right hsum (mul_pos (by norm_num) hb)
  exact (mul_le_mul_iff_left₀ hw).mp (by linarith only [hdiff])


/-- After the estimate on the old mean the required comparison is
polynomial. Replacing the average box cost q/b by z and then replacing b
by d can only decrease the slack. -/
private theorem endpoint {a d b q w : ℝ} (ha : 0 < a) (hb : 0 < b) (hbd : b ≤ d)
    (hq : q ≤ min a d * b) (hwdef : w = b * d - (b^2 - q)/2) :
    (a + d) * (a + d + max a d) * (b + q/b - 2*(a - min a d)) ≤
      4*d*(a*(a+d)+w) := by
  let z := min a d
  let p := (a+d)*(a+d+max a d)
  have hd := lt_of_lt_of_le hb hbd
  have hz : 0 ≤ z := le_min ha.le hd.le
  have hza : z ≤ a := min_le_left _ _
  have hp : 2*d*(d+z) ≤ p := by
    rw [mul_comm (2*d), show p = (a+d)*(a+d+max a d) from rfl]
    exact mul_le_mul (by linarith only [hza])
      (by linarith only [ha, le_max_right a d]) (by linarith only [hd])
      (add_pos ha hd).le
  have hp₁ : 0 ≤ p - 2*d*b := by
    have h := mul_le_mul_of_nonneg_left (show b ≤ d+z from by linarith)
      (show 0 ≤ 2*d by linarith)
    linarith only [hp, h]
  have hp₂ : 0 ≤ p - 2*d*(d-b+z) := by
    linarith only [hp, mul_pos hd hb]
  have h₁ := mul_nonneg hp₁ (sub_nonneg.mpr ((div_le_iff₀ hb).mpr hq))
  have h₂ := mul_nonneg hp₂ (sub_nonneg.mpr hbd)
  have h₃ : 0 ≤ 4*d*(a*(a+d)+d*(d+z)/2) - p*(d+z-2*(a-z)) := by
    unfold p z
    rcases le_total a d with h|h
    · rw [min_eq_left h,max_eq_right h]
      linarith only [mul_nonneg (mul_pos (add_pos ha hd) ha).le (sub_nonneg.mpr h)]
    rw [min_eq_right h,max_eq_left h]
    have hx : 0 ≤ 2*a+3*d := by linarith only [ha,hd]
    linarith only [mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr h)) hx]
  have he : b*(q/b) = q := by field_simp
  change p * (b + q/b - 2*(a-z)) ≤ _
  rw [hwdef]
  linarith only [h₁,h₂,h₃,congrArg (fun y => d*y) he]


/-- The fill inequality and the old mean estimate bound the cost
difference before truncation. -/
private theorem combine {a d b q k w m v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hbd : b ≤ d) (hw : 0 < w)
    (hk : k ≤ min a d * d)
    (hmean : 4 * m ≤ 2*d + 2*(k/d) + b + q/b + 2*min a d)
    (hend : (a+d) * (a+d+max a d) * (b + q/b - 2*(a - min a d)) ≤
      4*d*(a*(a+d)+w))
    (hfill : (a + m - v) * w ≤
      a * (v * (a+d) - (a*(a+d) + ((d^2 + k)/2 + a*(a+d))))) :
    (a+d+max a d) * max 0 ((a+m-v)/a) ≤ d := by
  have hd := lt_of_lt_of_le hb hbd
  have hT := add_pos ha hd
  have hP := add_pos hT (lt_of_lt_of_le ha (le_max_left a d))
  by_cases e : a + m - v ≤ 0
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg e ha.le), mul_zero]
    exact hd.le
  rw [max_eq_right (div_nonneg (le_of_not_ge e) ha.le), ← mul_div_assoc,
    div_le_iff₀ ha]
  have h₀ : k/d ≤ a :=
    (div_le_iff₀ hd).mpr (hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le))
  have h₁ : d*(k/d) = k := by field_simp
  have h₂ : 4*(m*(a+d) - ((d^2+k)/2 + a*(a+d))) ≤
      (a+d)*(b + q/b - 2*(a - min a d)) := by
    linarith only [mul_le_mul_of_nonneg_left hmean hT.le,
      mul_le_mul_of_nonneg_left h₀ ha.le, h₁]
  have h₃ : 4*(a+m-v)*(a*(a+d)+w) ≤ a*((a+d)*(b+q/b-2*(a-min a d))) := by
    linarith only [hfill, mul_le_mul_of_nonneg_left h₂ ha.le]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hP.le
  have h₅ := mul_le_mul_of_nonneg_left hend ha.le
  apply (mul_le_mul_iff_left₀ (add_pos (mul_pos ha hT) hw)).mp
  linarith only [h₄,h₅]

end Delay

theorem delay_bound {v m : ℝ} (hx : x ∉ s) (hp : Pos s c) (ha : 0 < c x)
    (hc : ∀ i ∈ s, c i ≤ c x) (hu : u ⊆ s) (hne : (s \ u).Nonempty)
    (hord : ∀ i ∈ s \ u, ∀ j ∈ u, c j ≤ c i)
    (hmean : J c s = J c u + (D c s - D c u) * W c u + m * (W c s - W c u))
    (hfill : (c x + m - v) * (W c s - W c u) ≤
      c x * (v * D c (insert x s) - (c x * D c (insert x s) + W c (insert x s)))) :
    (D c (insert x s) + max (c x) (D c s)) * (max 0 ((c x + m - v) / c x)) ≤ D c s := by
  have hps : Pos (s \ u) c := fun i hi => hp i (mem_sdiff.mp hi).1
  have hupper : ∀ i ∈ s, c i ≤ min (c x) (D c s) := by
    intro i hi
    refine le_min ?_ (Delay.box_le_total hp hi)
    by_cases hiu : i ∈ u
    · obtain ⟨j,hj⟩ := hne
      exact (hord j hj i hiu).trans (hc j (mem_sdiff.mp hj).1)
    exact hc i hi
  have htop : ∀ i ∈ s \ u, c i ≤ min (c x) (D c s) :=
    fun i hi => hupper i (mem_sdiff.mp hi).1
  have hD : D c s = D c (s \ u) + D c u := (sum_sdiff hu).symm
  have hQ : Q c s = Q c (s \ u) + Q c u := (sum_sdiff hu).symm
  have hR : R c s = R c (s \ u) + R c u := (sum_sdiff hu).symm
  have hb : 0 < D c (s \ u) := sum_pos hps hne
  have hbd : D c (s \ u) ≤ D c s := by
    have hu₀ : 0 ≤ D c u := sum_nonneg fun i hi => (hp i (hu hi)).le
    rw [hD]
    exact le_add_of_nonneg_right hu₀
  have hw : 0 < W c s - W c u := by
    have hq : 0 ≤ Q c (s \ u) := sum_nonneg fun _ _ => sq_nonneg _
    have hd : 0 ≤ D c u := sum_nonneg fun i hi => (hp i (hu hi)).le
    rw [W,W,hD,hQ]
    linarith only [hq, mul_nonneg hb.le hd, mul_pos hb hb]
  have hwdef : W c s - W c u =
      D c (s \ u) * D c s - ((D c (s \ u))^2 - Q c (s \ u))/2 := by
    rw [W,W,hD,hQ]
    ring
  have hm : m * (W c s - W c u) =
      D c (s \ u) * ((D c s)^2 / 2 - (D c (s \ u))^2 / 6) +
      (D c s - D c (s \ u)/2) * Q c (s \ u) + D c (s \ u) * Q c s / 2 +
      2 * R c (s \ u) / 3 := by
    simp only [J,W,hD,hQ,hR] at hmean ⊢
    linarith only [hmean]
  have hk := Delay.second hp hupper
  have hq := Delay.second hps htop
  have hqb : Q c (s \ u) ≤ (D c (s \ u))^2 := by
    rw [sq]
    exact Delay.second hps (fun _ hi => Delay.box_le_total hps hi)
  have havg := Delay.old_mean hb hbd hw hk hqb hq (Delay.third htop)
    (Delay.moments _ _) hwdef hm
  have hend := Delay.endpoint ha hb hbd hq hwdef
  rw [W_insert hx,D_insert hx] at hfill
  rw [D_insert hx]
  exact Delay.combine ha hb hbd hw hk havg hend hfill

end PairSearch
end
