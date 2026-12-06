import FreeBase
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.IntervalCases

namespace Free
open scoped Polynomial
noncomputable section

def bound (n : ℕ) : ℝ :=
  if n ≤ 1 then 8 else if n ≤ 3 then 25 else
  if n ≤ 5 then 50 else if n ≤ 6 then 70 else 105

theorem bound_pos (n : ℕ) : 0 < bound n := by
  unfold bound
  split_ifs <;> norm_num

theorem bound_mono : Monotone bound := by
  intro m n h
  unfold bound
  split_ifs <;> (try norm_num) <;> omega

private def signed (W : ℕ → ℝ[X]) (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ)^n * (W n).eval (-x)

private theorem signed_step (W : ℕ → ℝ[X])
    (h : ∀ x : ℝ, Rec x (fun n => (W n).eval (-x))) (x : ℝ) (n : ℕ) :
    signed W x (n+4) = (2*x-7)*signed W x (n+3) + (-11-3*x)*signed W x (n+2)
      - ((1+x)*(x^2+7))*signed W x (n+1) - 2*(1+x)^3*signed W x n := by
  have hn := h x n
  change (W (n+4)).eval (-x) = _ at hn
  simp only [signed, pow_add]
  rw [hn]
  ring

theorem boundary (W : ℕ → ℝ[X])
    (h : ∀ x : ℝ, Rec x (fun n => (W n).eval (-x)))
    (h0 : ∀ x : ℝ, (W 0).eval (-x) = 1)
    (h1 : ∀ x : ℝ, (W 1).eval (-x) = 1-x)
    (h2 : ∀ x : ℝ, (W 2).eval (-x) = 1-13*x+2*x^2)
    (h3 : ∀ x : ℝ, (W 3).eval (-x) = 1-80*x+44*x^2-3*x^3)
    (n : ℕ) : 0 < (-1 : ℝ)^n * (W n).eval (-(bound n)) := by
  have U0 (x : ℝ) : signed W x 0 = 1 := by simp [signed, h0]
  have U1 (x : ℝ) : signed W x 1 = x-1 := by simp [signed, h1]
  have U2 (x : ℝ) : signed W x 2 = 1-13*x+2*x^2 := by
    norm_num [signed, h2]
  have U3 (x : ℝ) : signed W x 3 = -1+80*x-44*x^2+3*x^3 := by
    norm_num [signed, h3]
    ring
  have step105 (m : ℕ) : signed W 105 (m+4) =
      203*signed W 105 (m+3) - 326*signed W 105 (m+2)
       - 1169392*signed W 105 (m+1) - 2382032*signed W 105 m := by
    have e := signed_step W h 105 m
    norm_num at e
    linarith only [e]
  have block (m : ℕ) :
      0 < signed W 105 (m+1) ∧
      135*signed W 105 (m+1) < signed W 105 (m+2) ∧
      135*signed W 105 (m+2) < signed W 105 (m+3) ∧
      135*signed W 105 (m+3) < signed W 105 (m+4) := by
    induction m with
    | zero =>
        have e := step105 0
        norm_num at e ⊢
        norm_num [U0, U1, U2, U3] at e ⊢
        linarith only [e]
    | succ m ih =>
        rcases ih with ⟨ha, hab, hbc, hcd⟩
        change 0 < signed W 105 (m+2) ∧
          135*signed W 105 (m+2) < signed W 105 (m+3) ∧
          135*signed W 105 (m+3) < signed W 105 (m+4) ∧
          135*signed W 105 (m+4) < signed W 105 (m+5)
        refine ⟨by linarith only [ha, hab], hbc, hcd, ?_⟩
        have e := step105 (m+1)
        simp only [Nat.add_assoc, Nat.reduceAdd] at e
        linarith only [e, ha, hab, hbc, hcd]
  change 0 < signed W (bound n) n
  by_cases hn : n ≤ 6
  · interval_cases n
    · norm_num [bound, U0]
    · norm_num [bound, U1]
    · norm_num [bound, U2]
    · norm_num [bound, U3]
    · norm_num [bound]
      have e4 := signed_step W h 50 0
      norm_num [U0, U1, U2, U3] at e4
      linarith only [e4]
    · norm_num [bound]
      have e4 := signed_step W h 50 0
      have e5 := signed_step W h 50 1
      norm_num [U0, U1, U2, U3] at e4 e5
      linarith only [e4, e5]
    · norm_num [bound]
      have e4 := signed_step W h 70 0
      have e5 := signed_step W h 70 1
      have e6 := signed_step W h 70 2
      norm_num [U0, U1, U2, U3] at e4 e5 e6
      linarith only [e4, e5, e6]
  · have hn1 : ¬ n ≤ 1 := by omega
    have hn3 : ¬ n ≤ 3 := by omega
    have hn5 : ¬ n ≤ 5 := by omega
    simp only [bound, if_neg hn1, if_neg hn3, if_neg hn5, if_neg hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    exact (block m).1

end
end Free
