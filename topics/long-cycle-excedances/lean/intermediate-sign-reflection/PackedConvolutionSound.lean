import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.PackedShard
open Polynomial Finset

/-- The low coefficient is stored first. -/
def packDigits (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: tail => a + (packDigits bits tail <<< bits)

def unpackDigits (bits : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | width+1, word => word % (1 <<< bits) :: unpackDigits bits width (word >>> bits)

def unpackConvolution (bits width : ℕ) (weights lag : List ℕ) : List ℕ :=
  unpackDigits bits width (packDigits bits weights * packDigits bits lag)

def maxDigit : List ℕ → ℕ
  | [] => 0
  | a :: tail => max a (maxDigit tail)

noncomputable def digitPolynomial : List ℕ → Polynomial ℕ
  | [] => 0
  | a :: tail => C a + X * digitPolynomial tail

private theorem eval_digitPolynomial (bits : ℕ) (digits : List ℕ) :
    (digitPolynomial digits).eval (2^bits) = packDigits bits digits := by
  induction digits with
  | nil => simp [digitPolynomial, packDigits]
  | cons a tail ih =>
    simp [digitPolynomial, packDigits, eval_add, eval_mul, ih, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem coeff_digitPolynomial (digits : List ℕ) (i : ℕ) :
    (digitPolynomial digits).coeff i = (digits[i]?).getD 0 := by
  induction digits generalizing i with
  | nil => simp [digitPolynomial]
  | cons a tail ih =>
    cases i with
    | zero => simp [digitPolynomial]
    | succ i => simp [digitPolynomial, coeff_X_mul, ih]

private theorem digit_le_maxDigit (digits : List ℕ) (i : ℕ) :
    (digits[i]?).getD 0 ≤ maxDigit digits := by
  induction digits generalizing i with
  | nil => simp [maxDigit]
  | cons a tail ih =>
    cases i with
    | zero => simp [maxDigit]
    | succ i => exact (ih i).trans (le_max_right ..)

private theorem eval_divX_step (p : Polynomial ℕ) (base : ℕ) :
    p.eval base = p.coeff 0 + p.divX.eval base * base := by
  calc
    p.eval base = (p.divX * X + C (p.coeff 0)).eval base :=
      congrArg (fun q : Polynomial ℕ => q.eval base) (divX_mul_X_add p).symm
    _ = _ := by simp [eval_add, Nat.add_comm]

private theorem read_unpacked_polynomial (p : Polynomial ℕ) {bits width : ℕ}
    (small : ∀ j < width, p.coeff j < 2^bits) {i : ℕ} (hi : i < width) :
    ((unpackDigits bits width (p.eval (2^bits)))[i]?).getD 0 = p.coeff i := by
  induction width generalizing p i with
  | zero => omega
  | succ w ih =>
    have hbase : 0 < (2 : ℕ)^bits := Nat.pow_pos (by decide)
    have hhead := small 0 (by omega)
    have hpow : (1 : ℕ) <<< bits = 2^bits := by simp [Nat.shiftLeft_eq]
    have low : p.eval (2^bits) % (1 <<< bits) = p.coeff 0 := by
      rw [hpow, eval_divX_step, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhead]
    have tail : p.eval (2^bits) >>> bits = p.divX.eval (2^bits) := by
      rw [Nat.shiftRight_eq_div_pow, eval_divX_step, Nat.add_mul_div_right _ _ hbase,
        Nat.div_eq_of_lt hhead, Nat.zero_add]
    cases i with
    | zero => exact low
    | succ i =>
      change ((unpackDigits bits w (p.eval (2^bits) >>> bits))[i]?).getD 0 = p.coeff (i+1)
      rw [tail, ← coeff_divX]
      exact ih p.divX (fun j hj => by simpa using small (j+1) (by omega)) (by omega)

private theorem coeff_digitProduct (a b : List ℕ) (i : ℕ) :
    (digitPolynomial a * digitPolynomial b).coeff i =
      ∑ j ∈ range (i+1), (a[j]?).getD 0 * (b[i-j]?).getD 0 := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_digitPolynomial]

/-- With this radix bound, multiplication gives the exact low convolution
coefficients. Higher coefficients can carry only toward higher indices. -/
theorem unpackConvolution_spec {bits width : ℕ} {a b : List ℕ}
    (limit : width * (maxDigit a * maxDigit b) < 2^bits) {i : ℕ} (hi : i < width) :
    ((unpackConvolution bits width a b)[i]?).getD 0 =
      ∑ j ∈ range (i+1), (a[j]?).getD 0 * (b[i-j]?).getD 0 := by
  rw [← coeff_digitProduct]
  unfold unpackConvolution
  rw [← eval_digitPolynomial, ← eval_digitPolynomial, ← eval_mul]
  refine read_unpacked_polynomial _ (fun j hj => ?_) hi
  rw [coeff_digitProduct]
  calc
    _ ≤ ∑ _ ∈ range (j+1), maxDigit a * maxDigit b :=
      sum_le_sum (fun u _ => Nat.mul_le_mul (digit_le_maxDigit a u) (digit_le_maxDigit b (j-u)))
    _ ≤ width * (maxDigit a * maxDigit b) := by
      simpa [sum_const, nsmul_eq_mul] using Nat.mul_le_mul_right (maxDigit a * maxDigit b) (show j+1 ≤ width by omega)
    _ < 2^bits := limit

#print axioms unpackConvolution_spec
end OpenMathResearch.LongCycleExcedances.PackedShard
