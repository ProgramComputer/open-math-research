import FinitePrefixIntervalArithmetic
import ActiveSignSeries
import LongCycleReducedRow

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FinitePrefix
open FiniteSigns Finset Polynomial

noncomputable def dyadicModulus (p bits : ℕ) : ℝ := (p:ℝ)/(2:ℝ)^bits

private theorem sign_not (negative : Bool) : sign (!negative) = -sign negative := by
  cases negative <;> norm_num [sign]

private theorem cast_signed_coefficient (negative : Bool) (c : ℕ) :
    ((if negative then -(Int.ofNat c) else Int.ofNat c : ℤ):ℝ) = sign negative * c := by
  cases negative <;> simp [sign]

private theorem lowerInterval_le (a b bits : ℕ) (row : List ℕ) (negative : Bool) {y : ℝ}
    (ha : (a:ℝ) ≤ (2:ℝ)^bits*y) (hb : (2:ℝ)^bits*y ≤ b) :
    (lowerInterval a b bits negative row : ℝ) ≤
      ((2:ℝ)^bits)^row.length * (sign negative * evaluate (-y) row) := by
  have hdy : 0 ≤ (2:ℝ)^bits*y := (Nat.cast_nonneg a).trans ha
  induction row generalizing negative with
  | nil => simp [lowerInterval,evaluate]
  | cons c row ih =>
    let v : ℝ := lowerInterval a b bits (!negative) row
    have hmin : min ((a:ℝ)*v) ((b:ℝ)*v) ≤ ((2:ℝ)^bits*y)*v := by
      by_cases hv : 0 ≤ v
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hv)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge hv))
    have hv : v ≤ ((2:ℝ)^bits)^row.length * (sign (!negative) * evaluate (-y) row) := ih _
    have hh := hmin.trans (mul_le_mul_of_nonneg_left hv hdy)
    simp only [lowerInterval, Int.cast_add, Int.cast_min, Int.cast_mul,
      Int.shiftLeft_eq, Int.cast_pow, Int.cast_ofNat, pow_mul, cast_signed_coefficient,
      List.length_cons, evaluate]
    change (sign negative * c) * ((2:ℝ)^bits)^(row.length+1) +
      min ((a:ℝ)*v) ((b:ℝ)*v) ≤ _
    calc
      _ ≤ (sign negative * c) * ((2:ℝ)^bits)^(row.length+1) +
          ((2:ℝ)^bits*y)*(((2:ℝ)^bits)^row.length * (sign (!negative) * evaluate (-y) row)) :=
        add_le_add_right hh _
      _ = _ := by rw [sign_not, pow_succ]; ring

private theorem evaluate_eq_sum (row : List ℕ) (x : ℝ) :
    evaluate x row = ∑ i ∈ range row.length, (coefficient row i:ℝ)*x^i := by
  induction row with
  | nil => simp [evaluate]
  | cons c row ih =>
    rw [evaluate, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [coefficient, List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one]
    rw [add_comm (c:ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [List.getElem?_cons_succ, pow_succ]
    ring

/-- A successful integer test gives the whole-polynomial sign at every
modulus in the dyadic interval, with the row authenticated only on its prefix. -/
theorem original_sign_on_interval {n k : ℕ} (hk : 2 ≤ k) (row : List ℕ)
    (hp : ∀ i < row.length, (coefficient row i:ℝ) = (canonicalReducedRow n k).coeff i)
    (a b bits : ℕ) (negative : Bool) (h : intervalOK n row a b bits negative = true)
    {y : ℝ} (hy : y ∈ Set.Icc (dyadicModulus a bits) (dyadicModulus b bits)) :
    0 < sign negative * (canonicalReducedRow n k).eval (-y) := by
  have hdata := of_decide_eq_true h
  rcases hdata with ⟨_,hr,hm⟩
  let D : ℝ := (2:ℝ)^bits
  let w : ℕ := row.length
  let U : ℝ := ((w:ℝ)+1)^n
  let V : ℝ := ((w:ℝ)+2)^n
  let B : ℝ := (b:ℝ)/D
  have hD : 0 < D := by dsimp [D]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have ha : (a:ℝ) ≤ D*y := by
    rw [mul_comm]; exact (div_le_iff₀ hD).mp hy.1
  have hb : D*y ≤ (b:ℝ) := by
    rw [mul_comm]; exact (le_div_iff₀ hD).mp hy.2
  have hy₀ : 0 ≤ y := (div_nonneg (Nat.cast_nonneg _) hD.le).trans hy.1
  have hr' : 2*(b:ℝ)*V ≤ U*D := by
    dsimp [V,U,w,D]
    rw [Nat.shiftLeft_eq] at hr
    exact_mod_cast hr
  have hratio : tailRatio n w B = B*V/U := by
    simp only [tailRatio, div_pow, V, U, mul_div_assoc]
  have hhalf : tailRatio n w B ≤ 1/2 := by
    rw [hratio]
    dsimp [B]
    rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (mul_pos hD hU)]
    linarith only [hr', show (1/2:ℝ)*(D*U)=U*D/2 by ring]
  have htail : tailBound n w B ≤ 2*U*B^w := by
    rw [tailBound, div_le_iff₀ (by linarith only [hhalf])]
    change U*B^w ≤ (2*U*B^w)*(1-tailRatio n w B)
    calc
      _ = (2*U*B^w)*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hhalf]) (by positivity)
  have hh := lowerInterval_le a b bits row negative ha hb
  have hm' : 2*U*(b:ℝ)^w < (lowerInterval a b bits negative row : ℝ) := by
    dsimp [U,w]
    exact_mod_cast hm
  have hstrict : 2*U*B^w < sign negative*evaluate (-y) row := by
    have hpositive : 0 < D^w := pow_pos hD _
    apply lt_of_mul_lt_mul_left _ hpositive.le
    calc
      D^w*(2*U*B^w) = 2*U*(b:ℝ)^w := by dsimp [B]; rw [div_pow]; field_simp
      _ < (lowerInterval a b bits negative row : ℝ) := hm'
      _ ≤ _ := hh
  have hval : evaluate (-y) row = prefixEval (canonicalReducedRow n k) w y := by
    rw [evaluate_eq_sum, prefixEval]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hp i (mem_range.mp hi)]
  have hq : tailRatio n w B < 1 := by linarith only [hhalf]
  apply signed_eval_pos_of_prefix_margin _ n w (B:=B) hy₀ hy.2 hq
    (fun i _ => canonical_coeff_envelope n k i hk)
  · cases negative <;> norm_num [sign]
  · rw [←hval]
    exact htail.trans_lt hstrict

#print axioms original_sign_on_interval
end OpenMathResearch.LongCycleExcedances.FinitePrefix
