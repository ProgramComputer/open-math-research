import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar weights for the decreasing subgradient schedule. -/

namespace Growth

private lemma scheduleStep {x y : ℝ} (h : y = x / 2 + Real.sqrt ((x / 2)^2 + 2)) :
    x ≤ y ∧ y * (y - x) = 2 := by
  rw [h]
  constructor
  · have hs : (x / 2)^2 ≤ (x / 2)^2 + 2 := by linarith
    linarith only [Real.le_sqrt_of_sq_le hs]
  · have hs : 0 ≤ (x / 2)^2 + 2 := by linarith [sq_nonneg (x / 2)]
    nlinarith only [Real.sq_sqrt hs]

private lemma scheduleMono {u : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, u i ≤ u (i+1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (h k hj)

/-- The map sending x to x(x − 1) reflects order on the interval [1, ∞). -/
private lemma quadCompare {x y : ℝ} (hy : 1 ≤ y)
    (h : x * (x - 1) ≤ y * (y - 1)) : x ≤ y := by
  by_contra! hxy
  have hp : 0 < x + y - 1 := by linarith
  nlinarith only [h, mul_pos (sub_pos.mpr hxy) hp]

private lemma rootSpec {z : ℝ} (hz : 0 ≤ z) :
    let x := (1 + Real.sqrt (1 + 4 * z)) / 2
    1 ≤ x ∧ x * (x - 1) = z := by
  have hs : 1 ≤ 1 + 4 * z := by linarith
  dsimp
  constructor
  · linarith only [Real.one_le_sqrt.mpr hs]
  · nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + 4 * z by linarith)]

/-- Comparing the quadratic at 1 + U − y gives the lower bound needed
to keep each decrease of B at most one. -/
private lemma rootLower {b y U : ℝ} (hb : 1 ≤ b) (hy : 1 ≤ y) (hU : y ≤ U)
    (he : b * (b - 1) = U * (U - y)) : U ≤ b * y := by
  have h : 1 + (U - y) ≤ b := by
    apply quadCompare hb
    rw [he, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hU)
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hy)]

/-- Subtract the adjacent quadratic identities and use the schedule to
eliminate the step size. This product equation also determines q. -/
private lemma adjacentProduct {b c x y U : ℝ} (hb : b * (b - 1) = U * (U - x))
    (hc : c * (c - 1) = U * (U - y)) (hstep : y * (y - x) = 2) :
    (b - c) * y * (b + c - 1) = 2 * U := by
  calc
    _ = (b * (b - 1) - c * (c - 1)) * y := by ring
    _ = y * (y - x) * U := by rw [hb, hc]; ring
    _ = _ := by rw [hstep]

private lemma dropLeOne {b c y U : ℝ} (hc : 1 ≤ c) (hy : 0 < y) (hl : U ≤ c * y)
    (he : (b - c) * y * (b + c - 1) = 2 * U) : b - c ≤ 1 := by
  by_contra! hd
  have ht : 2 * c < b + c - 1 := by linarith
  have hq : y < (b - c) * y := by simpa using mul_lt_mul_of_pos_right hd hy
  have hprod := mul_lt_mul hq ht.le (show 0 < 2 * c by linarith) (hy.trans hq).le
  nlinarith only [he, hl, hprod]

/-- With U fixed at the terminal value of the schedule, B solves
B(B − 1) = U(U − u) on the branch B ≥ 1. Each successive q is
the decrease in B multiplied by the new u. -/
theorem weights (u : ℕ → ℝ) (N : ℕ) (h0 : u 0 = 1)
    (hs : ∀ i < N, u (i+1) = u i / 2 + Real.sqrt ((u i / 2)^2 + 2)) :
    0 < u N ∧ ∃ B q : ℕ → ℝ, B 0 = u N ∧ q 0 = 1 ∧ B N = 1 ∧ q N = u N ∧
      (∀ i ≤ N, 0 < q i) ∧
      (∀ i < N, 0 < u (i+1) ∧ q i ≤ q (i+1) ∧ 0 ≤ B i - B (i+1) ∧
        B i - B (i+1) ≤ 1 ∧ (B i - B (i+1)) * u (i+1) = q (i+1) ∧
        2 * (B (i+1) * q (i+1) - u N) = q (i+1) * (1 - (B i - B (i+1)))) := by
  have hu : ∀ i < N, u i ≤ u (i+1) := fun i hi => (scheduleStep (hs i hi)).1
  have hlo : ∀ i ≤ N, 1 ≤ u i := fun i hi => h0 ▸ scheduleMono hu (Nat.zero_le i) hi
  have hhi : ∀ i ≤ N, u i ≤ u N := fun _ hi => scheduleMono hu hi le_rfl
  have hpos : ∀ i ≤ N, 0 < u i := fun i hi => zero_lt_one.trans_le (hlo i hi)
  have hU := hpos N le_rfl
  let B (i : ℕ) := (1 + Real.sqrt (1 + 4 * (u N * (u N - u i)))) / 2
  let q : ℕ → ℝ := fun
    | 0 => 1
    | i+1 => (B i - B (i+1)) * u (i+1)
  have hB : ∀ i ≤ N, 1 ≤ B i ∧ B i * (B i - 1) = u N * (u N - u i) :=
    fun i hi => rootSpec (mul_nonneg hU.le (sub_nonneg.mpr (hhi i hi)))
  have hB0 : B 0 = u N := by
    obtain ⟨hb, he⟩ := hB 0 (Nat.zero_le N)
    rw [h0] at he
    exact le_antisymm (quadCompare (hlo N le_rfl) he.le) (quadCompare hb he.ge)
  have hBN : B N = 1 := by
    obtain ⟨hb, he⟩ := hB N le_rfl
    exact le_antisymm (quadCompare le_rfl (by rw [he]; simp)) hb
  have hdec : ∀ i < N, B (i+1) ≤ B i := by
    intro i hi
    apply quadCompare (hB i hi.le).1
    rw [(hB (i+1) hi).2, (hB i hi.le).2]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hu i hi) _) hU.le
  have heq : ∀ i < N, q (i+1) * (B i + B (i+1) - 1) = 2 * u N :=
    fun i hi => adjacentProduct (hB i hi.le).2 (hB (i+1) hi).2 (scheduleStep (hs i hi)).2
  have hdrop : ∀ i < N, B i - B (i+1) ≤ 1 := by
    intro i hi
    obtain ⟨hc, he⟩ := hB (i+1) hi
    exact dropLeOne hc (hpos (i+1) hi) (rootLower hc (hlo (i+1) hi) (hhi (i+1) hi) he)
      (heq i hi)
  have hden : ∀ i < N, 0 < B i + B (i+1) - 1 := by
    intro i hi
    linarith only [(hB i hi.le).1, (hB (i+1) hi).1]
  have hq : ∀ i ≤ N, 0 < q i := by
    rintro (_ | i) hi
    · exact zero_lt_one
    · apply pos_of_mul_pos_left _ (hden i hi).le
      rw [heq i hi]
      exact mul_pos zero_lt_two hU
  -- The right-hand side of the product equation is constant, and
  -- its positive factor B i + B (i+1) − 1 decreases with i.
  have hinc : ∀ i < N, q i ≤ q (i+1) := by
    intro i hi
    apply le_of_mul_le_mul_right _ (hden i hi)
    rw [heq i hi]
    cases i with
    | zero =>
      change 1 * (B 0 + B 1 - 1) ≤ 2 * u N
      linarith only [hB0, hdec 0 hi]
    | succ i =>
      rw [← heq i (Nat.lt_of_succ_lt hi)]
      apply mul_le_mul_of_nonneg_left _ (hq (i+1) hi.le).le
      linarith only [hdec i (Nat.lt_of_succ_lt hi), hdec (i+1) hi]
  have hbalance : ∀ i < N, 2 * (B (i+1) * q (i+1) - u N) =
      q (i+1) * (1 - (B i - B (i+1))) := by
    intro i hi
    nlinarith only [heq i hi]
  -- When B reaches one, the balance gives q ≥ U. The bound on the
  -- decrease of B gives the opposite inequality.
  have hend : ∀ i ≤ N, B i = 1 → q i = u N := by
    rintro (_ | i) hi hb
    · exact hb.symm.trans hB0
    · apply le_antisymm
      · exact (mul_le_of_le_one_left (hpos (i+1) hi).le (hdrop i hi)).trans (hhi (i+1) hi)
      · have h := mul_nonneg (hq (i+1) hi).le (sub_nonneg.mpr (hdrop i hi))
        rw [← hbalance i hi, hb, one_mul] at h
        linarith only [h]
  refine ⟨hU, B, q, hB0, rfl, hBN, hend N le_rfl hBN, hq, ?_⟩
  exact fun i hi => ⟨hpos (i+1) hi, hinc i hi, sub_nonneg.mpr (hdec i hi),
    hdrop i hi, rfl, hbalance i hi⟩

end Growth
