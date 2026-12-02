import EndpointArithmetic
import Mathlib.Tactic

namespace OpenMathResearch.FiniteIncrement

/-- Loss of the word acceptance bound at one coefficient rank. -/
noncomputable def transformLoss (n r : ℕ) : ℝ :=
  2*(n:ℝ)*(1-1/(r:ℝ))^n

noncomputable def denominatorFloor (n q : ℕ) : ℝ := 1/(q:ℝ) - transformLoss n q

private theorem transformLoss_step {n r : ℕ} (hr : 0 < r) (h : r ≤ n+1) :
    transformLoss (n+1) r ≤ transformLoss n r := by
  have R : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  have base : 0 ≤ 1-1/(r:ℝ) := sub_nonneg.mpr ((div_le_one R).mpr one)
  have rel : (r:ℝ) ≤ n+1 := by exact_mod_cast h
  have a : 1 ≤ ((n:ℝ)+1)/r := (one_le_div R).mpr rel
  have step : ((n:ℝ)+1)*(1-1/(r:ℝ)) ≤ n := by
    rw [mul_sub, mul_one, mul_one_div]
    linarith
  have t := mul_le_mul_of_nonneg_left step (pow_nonneg base n)
  unfold transformLoss
  rw [Nat.cast_add_one,pow_succ]
  linarith only [t]

theorem transformLoss_size {N n r : ℕ} (hr : 0 < r) (hrN : r ≤ N) (h : N ≤ n) :
    transformLoss n r ≤ transformLoss N r := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih => exact (transformLoss_step hr (by omega)).trans ih

private theorem transformLoss_rank {n q Q : ℕ} (hq : 0 < q) (relative : q ≤ Q) :
    transformLoss n q ≤ transformLoss n Q := by
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have qone : (1:ℝ) ≤ q := by exact_mod_cast hq
  have recip := one_div_le_one_div_of_le qpos (Nat.cast_le.mpr relative : (q:ℝ) ≤ Q)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one qpos).mpr qone)) (by linarith only [recip]) _

theorem denominatorFloor_mono {N n q Q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q)
    (hQN : Q ≤ N) (hNn : N ≤ n) : denominatorFloor N Q ≤ denominatorFloor n q := by
  unfold denominatorFloor
  apply sub_le_sub
  · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr hqQ)
  · exact (transformLoss_rank hq hqQ).trans (transformLoss_size (by omega) hQN hNn)

private theorem loss_fraction (n r : ℕ) (hr : 0 < r) :
    transformLoss n r = 2*(n:ℝ)*(((r:ℝ)-1)^n)/(r:ℝ)^n := by
  have R : (r:ℝ) ≠ 0 := (Nat.cast_pos.mpr hr : (0:ℝ)<r).ne'
  have h : 1-1/(r:ℝ) = ((r:ℝ)-1)/r := by field_simp
  rw [transformLoss,h,div_pow,mul_div_assoc]

/-- Read a checked natural-number budget as bounds for the original real errors. -/
theorem budget_to_real (b : Block) {q cap : ℕ} (h : checksBudget b q cap = true)
    (hp : 0 < b.rank) (hq : 0 < q) :
    0 < denominatorFloor b.first q ∧
    (b.peak:ℝ)/(b.rank:ℝ)^b.first + b.rank * transformLoss b.first b.rank <
      ((cap:ℝ)/100)*denominatorFloor b.first q ∧
    b.rank * transformLoss (b.first+1) b.rank < (1/1000:ℝ)*denominatorFloor b.first q := by
  let n := b.first
  let p := b.rank
  change decide (2*n*q*(q-1)^n < q^n ∧
    100*((b.peak+2*n*p*(p-1)^n)*q^(n+1)) < cap*(p^n*(q^n-2*n*q*(q-1)^n)) ∧
    1000*(2*(n+1)*(p-1)^(n+1)*q^(n+1)) < p^n*(q^n-2*n*q*(q-1)^n)) = true at h
  obtain ⟨pos,near,loss⟩ := of_decide_eq_true h
  have P : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have Q : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  let D : ℝ := (q:ℝ)^n-2*n*q*((q:ℝ)-1)^n
  have castD : ((q^n-2*n*q*(q-1)^n : ℕ):ℝ) = D := by
    simp only [D,Nat.cast_sub pos.le,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one]
  have posD : 0 < D := by rw [←castD]; exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt pos)
  have nearR := (Nat.cast_lt (α := ℝ)).mpr near
  have lossR := (Nat.cast_lt (α := ℝ)).mpr loss
  simp only [Nat.cast_mul, castD, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub (show 1 ≤ p by omega)] at nearR lossR
  have floorEq : denominatorFloor n q = D / (q:ℝ)^(n+1) := by
    rw [denominatorFloor,loss_fraction _ _ hq,pow_succ]
    dsimp [D]
    field_simp
  have old : (b.peak:ℝ)/(p:ℝ)^n + p*transformLoss n p =
      ((b.peak:ℝ)+2*n*p*((p:ℝ)-1)^n)/(p:ℝ)^n := by
    rw [loss_fraction _ _ hp]
    ring
  have newEq : (p:ℝ)*transformLoss (n+1) p =
      (2*((n:ℝ)+1)*((p:ℝ)-1)^(n+1))/(p:ℝ)^n := by
    rw [loss_fraction _ _ hp,Nat.cast_add_one,pow_succ (p:ℝ)]
    field_simp
    rfl
  change 0 < denominatorFloor n q ∧ _ + (p:ℝ)*transformLoss n p < _*denominatorFloor n q ∧
    (p:ℝ)*transformLoss (n+1) p < _*denominatorFloor n q
  rw [floorEq,old,newEq]
  refine ⟨div_pos posD (by positivity),?_,?_⟩
  · rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [nearR]
  · rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [lossR]

end OpenMathResearch.FiniteIncrement
