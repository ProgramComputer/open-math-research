import CapFreeGrowth
import Mathlib.Tactic.IntervalCases

noncomputable section

open CapFreeGrowth Polynomial

namespace CapRationalEndpoint

private theorem vec0 (a b c d : ℝ) : ![a,b,c,d] (0 : Fin 4) = a := rfl
private theorem vec1 (a b c d : ℝ) : ![a,b,c,d] (1 : Fin 4) = b := rfl
private theorem vec2 (a b c d : ℝ) : ![a,b,c,d] (2 : Fin 4) = c := rfl
private theorem vec3 (a b c d : ℝ) : ![a,b,c,d] (3 : Fin 4) = d := rfl

private def step5 (v : Vec) : Vec :=
  step (-1) (step (-1) (step (-1) (step (-1) (step (-1) v))))

private theorem step5_entries (v : Vec) :
    step5 v =
      ![-64*v 0 - 128*v 1 - 64*v 2 - 256*v 3,
        24*v 0 + 48*v 1 + 20*v 2 + 84*v 3,
        -152*v 0 + 48*v 1 + 28*v 2 + 92*v 3,
        106*v 0 - 132*v 1 - 65*v 2 - 257*v 3] := by
  ext i
  fin_cases i <;> norm_num [step5, step, vec0, vec1, vec2, vec3] <;> ring

private theorem step5_abs {b : ℝ} (hb : 0 ≤ b) {v : Vec}
    (h : ∀ i, |v i| ≤ b) (i : Fin 4) : |step5 v i| ≤ 560*b := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  have h3 := abs_le.mp (h 3)
  apply abs_le.mpr
  rw [step5_entries]
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3] <;> constructor <;> linarith

private theorem weights_plus_five (n : ℕ) :
    weights (Free.row (n+5)) (-1) = step5 (weights (Free.row n) (-1)) := by
  show weights (Free.row (n+1+1+1+1+1)) (-1) = _
  rw [weights_succ, weights_succ, weights_succ, weights_succ, weights_succ]
  rfl

private theorem weights_abs (n : ℕ) (i : Fin 4) :
    |weights (Free.row n) (-1) i| ≤ 2*(18/5 : ℝ)^n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> fin_cases i <;>
        norm_num [Free.row, Free.advance, weights, vec0, vec1, vec2, vec3]
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
      rw [Nat.add_comm, weights_plus_five]
      apply (step5_abs (by positivity) (ih m (by omega)) i).trans
      rw [pow_add]
      have hpow : (560 : ℝ) ≤ (18/5 : ℝ)^5 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num : 0 ≤ (18/5 : ℝ)) m)]

theorem free_endpoint {n : ℕ} (hn : 107 ≤ n) :
    |(Free.poly n).eval (-1)| ≤ (37/10 : ℝ)^n/4 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [CapFreeGrowth.eval_row, CapFreeGrowth.select]
    have h0 := weights_abs n 0
    have h3 := weights_abs n 3
    calc
      _ ≤ |weights (Free.row n) (-1) 0| + |weights (Free.row n) (-1) 3| := abs_add_le _ _
      _ ≤ 4*(18/5 : ℝ)^n := by linarith
      _ ≤ (37/10 : ℝ)^(n+1)/4 := by
        have he : (36/37 : ℝ)^106 * 16 ≤ 37/10 := by norm_num
        have hrate : (36/37 : ℝ)^n ≤ (36/37 : ℝ)^106 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hh := (mul_le_mul_of_nonneg_right hrate (by norm_num : (0 : ℝ) ≤ 16)).trans he
        rw [show (36/37 : ℝ) = (18/5)/(37/10) by norm_num, div_pow,
          div_mul_eq_mul_div] at hh
        have h' := (div_le_iff₀ (pow_pos (by norm_num) n)).mp hh
        rw [pow_succ]
        linarith

#print axioms free_endpoint

end CapRationalEndpoint
