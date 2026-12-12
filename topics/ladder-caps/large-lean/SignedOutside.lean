import SignedChecks
import SignedSeries
import CapRates

noncomputable section
open scoped Classical

namespace SignedRows
open LadderMark Polynomial

theorem small_weighted (s n : ℕ) : |rowTail s n| / (23:ℝ)^(n+1) ≤
    ((1779/50)/((9/8)-1)*(1/(9/8))^s)*(53/184:ℝ)^(n+1) := by
  convert weighted_bound (by norm_num : (1:ℝ) < (9/8)) (by norm_num : (0:ℝ) ≤ (1779/50))
    (by norm_num : (0:ℝ) ≤ (53/8)) coeff_small s n using 1 <;> norm_num

theorem large_weighted (s n : ℕ) : |rowTail s n| / (23:ℝ)^(n+1) ≤
    ((143/500)/(4-1)*(1/4)^s)*(119/23:ℝ)^(n+1) :=
  weighted_bound (by norm_num) (by norm_num) (by norm_num) coeff_large s n

theorem summable_abs_rowTail (s : ℕ) : Summable (fun n => |rowTail s n| / (23:ℝ)^(n+1)) := by
  apply summable_geom_bound (by norm_num : (0:ℝ) ≤ 53/184) (by norm_num)
  intro n
  rw [abs_of_nonneg (by positivity : 0 ≤ |rowTail s n| / (23:ℝ)^(n+1))]
  exact small_weighted s n

theorem summable_rowTail (s : ℕ) : Summable (fun n => rowTail s n / (23:ℝ)^(n+1)) := by
  apply Summable.of_norm_bounded (summable_abs_rowTail s)
  intro n
  simp [Real.norm_eq_abs]

private theorem weighted_coeff_bound {c L B : ℝ} (hc : 0 < c) (hL : 0 < L)
    {f : ℕ → ℝ} {k : ℕ} (h : ∀ n, |f n| * c^k ≤ B * L^n) (n : ℕ) :
    |f n / (23:ℝ)^(n+1)| ≤ ((B/c^k)/L)*(L/23)^(n+1) := by
  have h23 : 0 < (23:ℝ)^(n+1) := by positivity
  have hc' : 0 < c^k := pow_pos hc _
  rw [abs_div,abs_of_pos h23]
  calc
    _ ≤ (B*L^n)/(c^k)/(23:ℝ)^(n+1) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hc').mpr (h n)) h23.le
    _ = _ := by
      rw [div_pow L 23 (n+1), ← mul_div_assoc]
      congr 1
      rw [pow_succ' L]
      field_simp

theorem summable_markedCoeff (k : ℕ) :
    Summable (fun n => (markedU (-1 : ℝ) n).coeff k / (23:ℝ)^(n+1)) := by
  apply summable_geom_bound (by norm_num : (0:ℝ) ≤ 53/184) (by norm_num)
  intro n
  have h := coeff_small n k
  have hc : 0 < (9/8:ℝ)^k := by positivity
  rw [abs_div,abs_of_pos (by positivity : 0 < (23:ℝ)^(n+1))]
  calc
    _ ≤ ((1779/50)*(53/8)^(n+1))/(9/8)^k/(23:ℝ)^(n+1) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hc).mpr h) (by positivity)
    _ = ((1779/50)/(9/8)^k)*(53/184:ℝ)^(n+1) := by
      rw [show (53/184:ℝ) = (53/8)/23 by norm_num, div_pow (53/8 : ℝ) 23 (n+1), ← mul_div_assoc]
      congr 1
      ring

theorem summable_markedEval_one :
    Summable (fun n => (markedU (-1 : ℝ) n).eval 1 / (23:ℝ)^(n+1)) := by
  refine ((summable_rowTail 0).add (summable_markedCoeff 0)).congr ?_
  intro n
  simp only [rowTail,zero_add,Finset.sum_range_one,← add_div,sub_add_cancel]

theorem summable_stateCoeff (s : Stage) (k : ℕ) :
    Summable (fun n => (rowU (-1 : ℝ) n s).coeff k / (23:ℝ)^(n+1)) := by
  apply summable_geom_bound
    (a := ((smallCertificate.D + smallCertificate.A)/(smallCertificate.q s + smallCertificate.p s)/(9/8)^k)/(53/8))
    (by norm_num : (0:ℝ) ≤ 53/184) (by norm_num)
  intro n
  have h := weighted_coeff_bound (c := 9/8) (L := 53/8) (by norm_num) (by norm_num)
    (fun i => smallCertificate.bound_state (by norm_num) (by norm_num) i k s) n
  convert h using 1 <;> norm_num

private theorem sum_geometric_tail {a q : ℝ} (ha : 0 ≤ a) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (m : ℕ) :
    (∑' i : ℕ, if m ≤ i then a*q^(i+1) else 0) = (a/(1-q))*q^(m+1) := by
  let f (i : ℕ) := if m ≤ i then a*q^(i+1) else 0
  have hs : Summable f := summable_geom_bound (a := a) hq₀ hq₁ (fun i => by
    dsimp [f]
    split
    · exact (abs_of_nonneg (mul_nonneg ha (pow_nonneg hq₀ (i+1)))).le
    · rw [abs_zero]
      exact mul_nonneg ha (pow_nonneg hq₀ (i+1)))
  change (∑' i, f i) = _
  rw [← hs.sum_add_tsum_nat_add m]
  have hzero : (∑ i ∈ Finset.range m, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [f, Nat.not_le_of_lt (Finset.mem_range.mp hi)]
  rw [hzero,zero_add]
  have hm (i : ℕ) : f (i+m) = (a*q^(m+1))*q^i := by
    have hmi : m ≤ i+m := by omega
    simp only [f,hmi,if_true]
    rw [show i+m+1 = m+1+i by omega,pow_add,mul_assoc]
  simp_rw [hm]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁]
  ring

theorem long_outside (s : ℕ) :
    (101/50:ℝ)^s * ∑' i, (if s < 2*(i+1) then |rowTail s i| / (23:ℝ)^(i+1) else 0) ≤
      400*(964/1000:ℝ)^s := by
  let m := s/2
  let q : ℝ := 53/184
  let a : ℝ := (1779/50)/((9/8)-1)*(1/(9/8))^s
  let f (i : ℕ) := if s < 2*(i+1) then |rowTail s i| / (23:ℝ)^(i+1) else 0
  let g (i : ℕ) := if m ≤ i then a*q^(i+1) else 0
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have q₀ : 0 ≤ q := by norm_num [q]
  have q₁ : q < 1 := by norm_num [q]
  have hfg (i : ℕ) : f i ≤ g i := by
    by_cases hi : m ≤ i
    · have hh : s < 2*(i+1) := by dsimp [m] at hi; omega
      simpa [f,g,hi,hh,a,q] using small_weighted s i
    · have hh : ¬ s < 2*(i+1) := by dsimp [m] at hi; omega
      simp [f,g,hi,hh]
  have hf : Summable f := (summable_abs_rowTail s).of_nonneg_of_le
    (fun i => by dsimp [f]; split <;> positivity)
    (fun i => by dsimp [f]; split
                 · exact le_rfl
                 · positivity)
  have hg : Summable g := summable_geom_bound (a := a) q₀ q₁ (fun i => by
    dsimp [g]
    split
    · exact (abs_of_nonneg (mul_nonneg ha (pow_nonneg q₀ (i+1)))).le
    · rw [abs_zero]
      exact mul_nonneg ha (pow_nonneg q₀ (i+1)))
  have hr : ((101/50:ℝ)/(9/8))^s * q^(m+1) ≤ (964/1000:ℝ)^s := by
    have hlen : s ≤ 2*(m+1) := by dsimp [m]; omega
    dsimp [q]
    have h := Rat.cast_le (K := ℝ).mpr (CapRates.longLength s (m+1) hlen)
    push_cast at h
    exact h
  change (101/50:ℝ)^s * (∑' i, f i) ≤ _
  calc
    _ ≤ (101/50:ℝ)^s * (∑' i, g i) :=
      mul_le_mul_of_nonneg_left (hf.tsum_le_tsum hfg hg) (by positivity)
    _ = ((1779/50)/((9/8)-1)/(1-q))*(((101/50:ℝ)/(9/8))^s * q^(m+1)) := by
      rw [sum_geometric_tail ha q₀ q₁]
      dsimp [a]
      rw [show (101/50:ℝ)/(9/8) = (101/50)*(1/(9/8)) by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ hr
      · norm_num [q]
      · positivity
      · norm_num

private theorem sum_geometric_head {q : ℝ} (hq : 1 < q) (m : ℕ) :
    ∑ i ∈ Finset.range m, q^(i+1) ≤ q/(q-1)*q^m := by
  simp_rw [pow_succ']
  rw [← Finset.mul_sum,geom_sum_eq hq.ne']
  have hd : 0 < q-1 := by linarith
  have hq₀ : 0 ≤ q := by linarith
  calc
    _ ≤ q * (q^m/(q-1)) := by
      apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hd.le) hq₀
    _ = _ := by ring

theorem short_outside (s : ℕ) :
    (101/50:ℝ)^s * ∑' i, (if 5*(i+1) < 2*s then |rowTail s i| / (23:ℝ)^(i+1) else 0) ≤
      (119/1000)*(975/1000:ℝ)^s := by
  let m := 2*s/5
  let q : ℝ := 119/23
  let a : ℝ := (143/500)/(4-1)*(1/4)^s
  let f (i : ℕ) := if 5*(i+1) < 2*s then |rowTail s i| / (23:ℝ)^(i+1) else 0
  have hOut (i : ℕ) (hi : i ∉ Finset.range m) : f i = 0 := by
    have hi' : m ≤ i := by simpa using hi
    have hn : ¬ 5*(i+1) < 2*s := by dsimp [m] at hi'; omega
    simp [f,hn]
  have hfg (i : ℕ) : f i ≤ a*q^(i+1) := by
    dsimp [f]
    split
    · exact large_weighted s i
    · dsimp [a,q]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hq : 1 < q := by norm_num [q]
  have hr : ((101/50:ℝ)/4)^s * q^m ≤ (975/1000:ℝ)^s := by
    have hlen : 5*m ≤ 2*s := by dsimp [m]; omega
    dsimp [q]
    have h := Rat.cast_le (K := ℝ).mpr (CapRates.shortLength s m hlen)
    push_cast at h
    exact h
  change (101/50:ℝ)^s * (∑' i, f i) ≤ _
  rw [tsum_eq_sum hOut]
  calc
    _ ≤ (101/50:ℝ)^s * ∑ i ∈ Finset.range m, a*q^(i+1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hfg i) (by positivity)
    _ ≤ (101/50:ℝ)^s * (a*(q/(q-1)*q^m)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_geometric_head hq m) ha)
        (by positivity)
    _ = ((143/500)/(4-1)*(q/(q-1)))*(((101/50:ℝ)/4)^s*q^m) := by
      dsimp [a]
      rw [show (101/50:ℝ)/4 = (101/50)*(1/4) by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ hr
      · norm_num [q]
      · positivity
      · norm_num

#print axioms summable_abs_rowTail
#print axioms summable_markedCoeff
#print axioms summable_stateCoeff
#print axioms long_outside
#print axioms short_outside

end SignedRows
