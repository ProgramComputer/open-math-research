import Mathlib.Tactic

namespace CapRates

/-- Replace a fractional length exponent by an integer power comparison. -/
theorem growing {q b r : ℚ} {i j n s : ℕ}
    (hq : 1 ≤ q) (hb : 0 ≤ b) (hr : 0 ≤ r) (hj : j ≠ 0)
    (hlen : n*j ≤ s*i) (hrate : b^j * q^i ≤ r^j) :
    b^s * q^n ≤ r^s := by
  apply le_of_not_gt
  intro h
  have hs : (r^s)^j < (b^s*q^n)^j := pow_lt_pow_left₀ h (pow_nonneg hr _) hj
  have he : (q^n)^j ≤ (q^i)^s := by
    simpa [←pow_mul, Nat.mul_comm i s] using pow_le_pow_right₀ hq hlen
  have w : (b^s*q^n)^j ≤ (r^s)^j := calc
    _ = (b^j)^s * (q^n)^j := by simp only [mul_pow, ←pow_mul, Nat.mul_comm s j]
    _ ≤ (b^j)^s * (q^i)^s := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (b^j * q^i)^s := by rw [mul_pow]
    _ ≤ (r^j)^s := pow_le_pow_left₀ (by positivity) hrate s
    _ = (r^s)^j := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
  exact hs.not_ge w

theorem decaying {q b r : ℚ} {i j n s : ℕ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hb : 0 ≤ b) (hr : 0 ≤ r) (hj : j ≠ 0)
    (hlen : s*i ≤ n*j) (hrate : b^j * q^i ≤ r^j) :
    b^s * q^n ≤ r^s := by
  apply le_of_not_gt
  intro h
  have hs : (r^s)^j < (b^s*q^n)^j := pow_lt_pow_left₀ h (pow_nonneg hr _) hj
  have he : (q^n)^j ≤ (q^i)^s := by
    simpa [←pow_mul, Nat.mul_comm i s] using pow_le_pow_of_le_one hq hq1 hlen
  have w : (b^s*q^n)^j ≤ (r^s)^j := calc
    _ = (b^j)^s * (q^n)^j := by simp only [mul_pow, ←pow_mul, Nat.mul_comm s j]
    _ ≤ (b^j)^s * (q^i)^s := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (b^j * q^i)^s := by rw [mul_pow]
    _ ≤ (r^j)^s := pow_le_pow_left₀ (by positivity) hrate s
    _ = (r^s)^j := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
  exact hs.not_ge w

theorem shortLength (s n : ℕ) (h : 5*n ≤ 2*s) :
    ((101/50:ℚ)/4)^s * (119/23:ℚ)^n ≤ (975/1000:ℚ)^s := by
  apply growing (i:=2) (j:=5) <;> first | omega | norm_num

theorem longLength (s n : ℕ) (h : s ≤ 2*n) :
    ((101/50:ℚ)/(9/8))^s * (53/184:ℚ)^n ≤ (964/1000:ℚ)^s := by
  apply decaying (i:=1) (j:=2) <;> first | omega | norm_num

theorem realRootedWindow (s n : ℕ) (h : 2*s ≤ 5*n) :
    (101/50:ℚ)^s * (37/230:ℚ)^n ≤ (973/1000:ℚ)^s := by
  apply decaying (i:=2) (j:=5) <;> first | omega | norm_num

theorem totalError (s : ℕ) (h : 266 ≤ s) :
    400*(964/1000:ℚ)^s + (119/1000:ℚ)*(975/1000:ℚ)^s +
      (597/1000:ℚ)*(973/1000:ℚ)^s < 1/20 := by
  have dec {r : ℚ} (hr : 0 ≤ r) (hr1 : r ≤ 1) : r^s ≤ r^266 :=
    pow_le_pow_of_le_one hr hr1 h
  calc
    _ ≤ 400*(964/1000:ℚ)^266 + (119/1000:ℚ)*(975/1000:ℚ)^266 +
        (597/1000:ℚ)*(973/1000:ℚ)^266 := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (dec (r:=964/1000) (by norm_num) (by norm_num)) (by norm_num))
        (mul_le_mul_of_nonneg_left (dec (r:=975/1000) (by norm_num) (by norm_num)) (by norm_num)))
        (mul_le_mul_of_nonneg_left (dec (r:=973/1000) (by norm_num) (by norm_num)) (by norm_num))
    _ < _ := by decide +kernel

#print axioms CapRates.totalError
end CapRates
