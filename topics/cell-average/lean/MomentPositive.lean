import Riemann

/-! A polynomial nonnegative on the closed square has nonnegative
integrated traces on both pairs of opposite sides. -/
noncomputable section
namespace CellAverage

def halfSum (f : ℝ → ℝ) (x : ℝ) := (f x + f (-x)) / 2
def Avg (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → |sample n (halfSum f) - n * z| ≤ K

variable {f g : ℝ → ℝ} {z t : ℝ}

theorem Avg.zero : Avg (fun _ => 0) 0 := by
  refine ⟨0, le_rfl, ?_⟩
  intro n _
  simp [sample,halfSum]

theorem Avg.power (k : ℕ) : Avg (fun x => x^k) (moment k) := by
  by_cases h : Even k
  · refine ⟨1, zero_le_one, ?_⟩
    intro n hn
    have hf : halfSum (fun x => x^k) = fun x => x^k := by
      funext x
      simp only [halfSum,h.neg_pow]
      ring
    rw [hf]
    simpa only [moment,endPt,ite_eq_left (Nat.even_iff.mp h)] using power_estimate k n hn
  · refine ⟨0, le_rfl, ?_⟩
    intro n _
    simp [sample,halfSum,(Nat.not_even_iff_odd.mp h).neg_pow,moment,endPt,
      ite_eq_right (mt Nat.even_iff.mpr h)]

theorem Avg.smul (hf : Avg f z) (a : ℝ) : Avg (fun x => a * f x) (a*z) := by
  obtain ⟨K,hK,h⟩ := hf
  refine ⟨|a| * K, mul_nonneg (abs_nonneg _) hK, ?_⟩
  intro n hn
  have e : halfSum (fun x => a * f x) = fun x => a * halfSum f x := by
    funext x
    unfold halfSum
    ring
  rw [e]
  have q : sample n (fun x => a * halfSum f x) = a * sample n (halfSum f) := by
    simp only [sample,Finset.mul_sum]
  rw [q, mul_left_comm (n:ℝ) a, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg a)

theorem Avg.add (hf : Avg f z) (hg : Avg g t) : Avg (fun x => f x + g x) (z+t) := by
  obtain ⟨K,hK,h⟩ := hf
  obtain ⟨M,hM,u⟩ := hg
  refine ⟨K+M, add_nonneg hK hM, ?_⟩
  intro n hn
  have e : halfSum (fun x => f x + g x) = fun x => halfSum f x + halfSum g x := by
    funext x
    unfold halfSum
    ring
  have q : sample n (fun x => halfSum f x + halfSum g x) =
      sample n (halfSum f) + sample n (halfSum g) := by
    simp only [sample, Finset.sum_add_distrib]
  rw [e,q,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h n hn) (u n hn))

theorem Avg.nonneg (hf : Avg f z) (h : ∀ x, -1 ≤ x → x ≤ 1 → 0 ≤ f x) : 0 ≤ z := by
  obtain ⟨K,hK,u⟩ := hf
  by_contra! e
  have hz := neg_pos.mpr e
  obtain ⟨n,hn⟩ := exists_nat_gt (K/(-z))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg hK hz.le) hn
  have s : 0 ≤ sample n (halfSum f) := by
    apply Finset.sum_nonneg
    intro i hi
    have b : (i:ℝ)+1 ≤ n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have a := div_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℝ) i) zero_le_one) hn'.le
    have c := (div_le_one hn').mpr b
    exact div_nonneg (add_nonneg (h _ (by linarith only [a]) c)
      (h _ (by linarith only [c]) (by linarith only [a]))) (by norm_num)
  have r := le_of_abs_le (u n (Nat.cast_pos.mp hn'))
  linarith only [r,s,(div_lt_iff₀ hz).mp hn]

end CellAverage
