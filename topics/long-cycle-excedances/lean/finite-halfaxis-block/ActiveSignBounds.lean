import ActiveSignArithmetic
import Mathlib.Data.List.Chain
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FiniteSigns

noncomputable def sign (negative : Bool) : ℝ := if negative then -1 else 1

theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem sign_odd (i : ℕ) : sign (odd i) = (-1:ℝ)^i := by
  rcases Nat.even_or_odd i with he | ho
  · have h : i%2 = 0 := Nat.even_iff.mp he
    simp [sign,odd,h,he.neg_one_pow]
  · have h : i%2 = 1 := Nat.odd_iff.mp ho
    simp [sign,odd,h,ho.neg_one_pow]

noncomputable def alternatingSum : List ℝ → ℝ
  | [] => 0
  | t :: ts => t - alternatingSum ts

theorem alternatingSum_append (xs ys : List ℝ) :
    alternatingSum (xs ++ ys) = alternatingSum xs + (-1:ℝ)^xs.length * alternatingSum ys := by
  induction xs with
  | nil => simp [alternatingSum]
  | cons x xs ih =>
    simp only [List.cons_append,alternatingSum,ih,List.length_cons,pow_succ]
    ring

theorem alternatingSum_reverse (xs : List ℝ) :
    alternatingSum xs.reverse = (-1:ℝ)^(xs.length-1)*alternatingSum xs := by
  induction xs with
  | nil => simp [alternatingSum]
  | cons x xs ih =>
    cases xs with
    | nil => simp [alternatingSum]
    | cons y ys =>
      let tail := y :: ys
      change alternatingSum (x :: tail).reverse = _
      have hlen : tail.length-1+1=tail.length := by simp [tail]
      have hpow : (-1:ℝ)^tail.length = -((-1:ℝ)^(tail.length-1)) := by
        calc
          _ = (-1:ℝ)^(tail.length-1+1) := congrArg (fun i : ℕ => (-1:ℝ)^i) hlen.symm
          _ = _ := by rw [pow_succ,mul_neg_one]
      rw [List.reverse_cons,alternatingSum_append]
      change alternatingSum tail.reverse+(-1:ℝ)^tail.reverse.length*alternatingSum [x] = _
      rw [show alternatingSum tail.reverse=(-1:ℝ)^(tail.length-1)*alternatingSum tail from ih]
      simp only [List.length_reverse,List.length_cons,Nat.add_sub_cancel,alternatingSum,sub_zero]
      change (-1:ℝ)^(tail.length-1)*alternatingSum tail+(-1:ℝ)^tail.length*x =
        (-1:ℝ)^tail.length*(x-alternatingSum tail)
      rw [hpow]
      ring

/-- A decreasing nonnegative list has alternating sum between zero and its
first term. Reversing a head uses the last index to carry the sign. -/
theorem alternatingSum_bounds (xs : List ℝ) (hpos : ∀ t ∈ xs, 0 ≤ t)
    (hdec : xs.IsChain (fun x y => y ≤ x)) :
    0 ≤ alternatingSum xs ∧ alternatingSum xs ≤ xs.headD 0 := by
  induction xs with
  | nil => simp [alternatingSum]
  | cons x xs ih =>
    cases xs with
    | nil => simpa [alternatingSum] using hpos x (by simp)
    | cons y ys =>
      obtain ⟨hxy,hrest⟩ := List.isChain_cons_cons.mp hdec
      have h := ih (fun t ht => hpos t (List.mem_cons_of_mem x ht)) hrest
      simp only [List.headD_cons] at h
      change 0 ≤ x-alternatingSum (y::ys) ∧ x-alternatingSum (y::ys) ≤ x
      exact ⟨by linarith only [h.2,hxy],by linarith only [h.1]⟩

/-- A remainder of the same parity helps the required sign. An opposite
remainder can cost at most its first term. -/
theorem alternatingSum_parity_loss (xs : List ℝ) (hpos : ∀ t ∈ xs, 0 ≤ t)
    (hdec : xs.IsChain (fun x y => y ≤ x)) (negative : Bool) :
    -(if negative then xs.headD 0 else 0) ≤ sign negative*alternatingSum xs := by
  obtain ⟨hl,hu⟩ := alternatingSum_bounds xs hpos hdec
  cases negative
  · simpa [sign] using hl
  · simpa [sign] using neg_le_neg hu

/-- A checked local descent of a positive log-concave sequence continues
through all subsequent adjacent indices. -/
theorem falling_after {f : ℕ → ℝ} {length first : ℕ}
    (hpos : ∀ i < length, 0 < f i)
    (hlc : ∀ i, i+2 < length → f i*f (i+2) ≤ (f (i+1))^2)
    (hfirst : f (first+1) ≤ f first) :
    ∀ i, first ≤ i → i+1 < length → f (i+1) ≤ f i := by
  intro i
  induction i with
  | zero =>
    intro h _
    have he : first=0 := by omega
    simpa only [he] using hfirst
  | succ i ih =>
    intro hi hb
    by_cases eq : first=i+1
    · simpa only [eq] using hfirst
    have hprev := ih (by omega) (by omega)
    have hm := (mul_le_mul_of_nonneg_right hprev (hpos (i+2) (by omega)).le).trans (hlc i (by omega))
    rw [pow_two] at hm
    exact le_of_mul_le_mul_left hm (hpos (i+1) (by omega))

/-- A checked local rise of a positive log-concave sequence continues
backwards through all earlier adjacent indices. -/
theorem rising_before {f : ℕ → ℝ} {length last : ℕ} (hlast : last+1 < length)
    (hpos : ∀ i < length, 0 < f i)
    (hlc : ∀ i, i+2 < length → f i*f (i+2) ≤ (f (i+1))^2)
    (hstep : f last ≤ f (last+1)) :
    ∀ i ≤ last, f i ≤ f (i+1) := by
  have hlocal : ∀ dist ≤ last, f (last-dist) ≤ f (last-dist+1) := by
    intro dist
    induction dist with
    | zero => simpa using hstep
    | succ dist ih =>
      intro hd
      let i := last-(dist+1)
      have hEq : last-dist=i+1 := by dsimp [i]; omega
      have hr : f (i+1) ≤ f (i+2) := by
        have h := ih (by omega)
        simpa only [hEq,Nat.add_assoc] using h
      have hm := (mul_le_mul_of_nonneg_left hr (hpos i (by dsimp [i]; omega)).le).trans
        (hlc i (by dsimp [i]; omega))
      rw [pow_two] at hm
      exact le_of_mul_le_mul_right hm (hpos (i+1) (by dsimp [i]; omega))
  intro i hi
  have h := hlocal (last-i) (by omega)
  rwa [show last-(last-i)=i by omega] at h

#print axioms alternatingSum_reverse
#print axioms alternatingSum_parity_loss
#print axioms falling_after
#print axioms rising_before
end OpenMathResearch.LongCycleExcedances.FiniteSigns
