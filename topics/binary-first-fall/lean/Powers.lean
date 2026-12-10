import Polar
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic

open scoped BigOperators

namespace Semaev

variable {ι K L : Type*} [Fintype ι] [Field K] [Field L]

private def mapFunction (φ : K →+* L) :
    ((ι → ZMod 2) → K) →+* ((ι → ZMod 2) → L) where
  toFun f x := φ (f x)
  map_one' := by funext x; exact map_one φ
  map_mul' f g := by funext x; exact map_mul φ (f x) (g x)
  map_zero' := by funext x; exact map_zero φ
  map_add' f g := by funext x; exact map_add φ (f x) (g x)

private theorem mapFunction_lin (φ : K →+* L) (u : ι → K) :
    mapFunction φ (lin u) = lin (fun i => φ (u i)) := by
  funext x
  change φ (lin u x) = lin (fun i => φ (u i)) x
  simp only [lin, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem LeDeg.mapRingHom {d : ℕ} {f : (ι → ZMod 2) → K} (hf : LeDeg d f)
    (φ : K →+* L) : LeDeg d (fun x => φ (f x)) := by
  change LeDeg d (mapFunction φ f)
  induction hf with
  | const d c => exact LeDeg.const d (φ c)
  | add _ _ ihf ihg => rw [map_add]; exact ihf.add ihg
  | @smul d f c _ ih =>
    change LeDeg d (mapFunction φ ((fun _ => c) * f))
    rw [map_mul]
    exact ih.smul (φ c)
  | lin_mul u _ ih =>
    rw [map_mul, mapFunction_lin]
    exact ih.lin_mul _

variable [CharP K 2]

/-- Apply the j-th binary Frobenius to every coefficient of a linear form. -/
def binFrob (j : ℕ) (u : ι → K) : ι → K :=
  fun i => u i ^ (2 ^ j)

omit [Fintype ι] [CharP K 2] in
theorem binFrob_add (a b : ℕ) (u : ι → K) :
    binFrob a (binFrob b u) = binFrob (a + b) u := by
  funext i
  simp only [binFrob, ← pow_mul, pow_add, mul_comm]

/-- Frobenius acts on a Boolean linear form by acting on its coefficients,
because it fixes the values zero and one of each Boolean coordinate. -/
theorem lin_pow_two (u : ι → K) (j : ℕ) :
    (lin u) ^ (2 ^ j) = lin (binFrob j u) := by
  exact mapFunction_lin (iterateFrobenius K 2 j) u

/-- Pointwise binary Frobenius preserves a Boolean degree bound. -/
theorem LeDeg.frobenius {d : ℕ} {f : (ι → ZMod 2) → K} (hf : LeDeg d f) (j : ℕ) :
    LeDeg d (f ^ (2 ^ j)) :=
  hf.mapRingHom (iterateFrobenius K 2 j)

omit [Fintype ι] [CharP K 2] in
/-- Coefficient conjugation is periodic in a field of order two to the n. -/
theorem binFrob_mod [Fintype K] {n : ℕ} (hn : Fintype.card K = 2 ^ n)
    (j : ℕ) (u : ι → K) : binFrob (j % n) u = binFrob j u := by
  have period : Function.Periodic (fun a => binFrob a u) n := by
    intro a
    funext i
    change u i ^ (2 ^ (a + n)) = u i ^ (2 ^ a)
    rw [pow_add, mul_comm (2 ^ a), pow_mul, ← hn, FiniteField.pow_card]
  exact period.map_mod_nat j

/-- The binary expansion with every bit set gives the product of all the
Frobenius forms at successive exponents. -/
theorem lin_pow_mersenne (u : ι → K) (r : ℕ) :
    (lin u) ^ (2 ^ r - 1) = ∏ j : Fin r, lin (binFrob j.val u) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    have hpow : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 2 ^ r := by
      have hp : 0 < 2 ^ r := by positivity
      rw [pow_succ]
      omega
    rw [hpow, pow_add, ih, lin_pow_two]
    rfl

private theorem leDeg_lin_pow_lt (u : ι → K) (e r : ℕ) (he : e < 2 ^ r) :
    LeDeg r ((lin u) ^ e) := by
  induction r generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    rw [hz, pow_zero]
    exact LeDeg.const 0 1
  | succ r ih =>
    by_cases h : e < 2 ^ r
    · exact (ih e h).mono (Nat.le_succ r)
    · have hrest : e - 2 ^ r < 2 ^ r := by
        rw [pow_succ] at he
        omega
      have hsum : e = 2 ^ r + (e - 2 ^ r) := by omega
      conv in (lin u) ^ e => rw [hsum, pow_add, lin_pow_two]
      exact (ih (e - 2 ^ r) hrest).lin_mul (binFrob r u)

private theorem leDeg_lin_pow_of_lt_mersenne (u : ι → K) (e r : ℕ)
    (he : e < 2 ^ r - 1) : LeDeg (r - 1) ((lin u) ^ e) := by
  induction r generalizing e with
  | zero => simp at he
  | succ r ih =>
    change LeDeg r ((lin u) ^ e)
    by_cases h : e < 2 ^ r
    · exact leDeg_lin_pow_lt u e r h
    · have hrest : e - 2 ^ r < 2 ^ r - 1 := by
        rw [pow_succ] at he
        omega
      have hr : r - 1 + 1 = r := by
        cases r with
        | zero => simp at hrest
        | succ r => rfl
      have hsum : e = 2 ^ r + (e - 2 ^ r) := by omega
      conv in (lin u) ^ e => rw [hsum, pow_add, lin_pow_two]
      simpa only [hr] using (ih (e - 2 ^ r) hrest).lin_mul (binFrob r u)

theorem leDeg_lin_pow (u : ι → K) (e r : ℕ) (hr : 2 ≤ r) (he : e ≤ 2 ^ r) :
    LeDeg r ((lin u) ^ e) := by
  rcases lt_or_eq_of_le he with h | rfl
  · exact leDeg_lin_pow_lt u e r h
  · rw [lin_pow_two]
    exact (LeDeg.lin _).mono (by omega)

theorem leDeg_lin_pow_of_ne (u : ι → K) (e r : ℕ) (hr : 2 ≤ r) (he : e ≤ 2 ^ r)
    (hne : e ≠ 2 ^ r - 1) : LeDeg (r - 1) ((lin u) ^ e) := by
  rcases lt_or_eq_of_le he with h | rfl
  · exact leDeg_lin_pow_of_lt_mersenne u e r (by omega)
  · rw [lin_pow_two]
    exact (LeDeg.lin _).mono (by omega)

/-- Frobenius shifts the exponents in a product with all binary bits set. -/
theorem lin_pow_mersenne_frobenius (u : ι → K) (r j : ℕ) :
    ((lin u) ^ (2 ^ r - 1)) ^ (2 ^ j) =
      ∏ a : Fin r, lin (binFrob (j + a.val) u) := by
  rw [← pow_mul, mul_comm, pow_mul, lin_pow_two, lin_pow_mersenne]
  apply Finset.prod_congr rfl
  intro a _
  rw [binFrob_add, add_comm a.val j]

end Semaev
