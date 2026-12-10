import FiveResidual
import FiveStride
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open scoped BigOperators
open Polynomial

namespace Five.Packed

open Ladder

set_option maxHeartbeats 100000000
set_option maxRecDepth 64000

private def packedCoeff (w k n : ℕ) : Code :=
  if n = 210*k then C 1 else
    match strideIndex 210 k n with
    | some i => C 0 - hom (Y w) (C 1) (2*k*(i.val+1)) (coeff k i)
    | none => C 0

private theorem repCoeff (w : ℕ) (x : ℝ) {k : ℕ} (hk : k = 1 ∨ k = 2) (n : ℕ) :
    Rep w x (packedCoeff w k n)
      ((stridePoly 210 k (fun i => ev x (coeff k i))).coeff n) := by
  have hp : 0 < k := by rcases hk with rfl | rfl <;> decide
  rw [coeff_stride 210 k hp]
  unfold packedCoeff
  split
  · simpa using repC w x 1
  · cases hi : strideIndex 210 k n with
    | some i =>
      have hu : Rep w x (Y w) (x*1) := by simpa using repY w x
      have hv : Rep w x (C 1) 1 := by simpa using repC w x 1
      have hh := repHom hu hv _ _ (clen k hk i)
      simpa using (repC w x 0).sub hh
    | none => simpa using repC w x 0

private noncomputable def reflected (a : Fin 210 → ℝ) : ℝ[X] :=
  stridePoly 210 1 (fun i => (-1 : ℝ)^(209-i.val) * a i)

private theorem coeff_reflected (a : Fin 210 → ℝ) (n : ℕ) :
    (reflected a).coeff n = (-1 : ℝ)^n * (stridePoly 210 1 a).coeff n := by
  rw [reflected, coeff_stride 210 1 (by decide), coeff_stride 210 1 (by decide)]
  by_cases hn : n = 210
  · subst n
    norm_num
  · have hn' : n ≠ 210*1 := by simpa using hn
    simp only [hn', if_false]
    unfold strideIndex
    by_cases h : n/1 < 210 ∧ n%1 = 0
    · rw [dif_pos h]
      have hlt : n < 210 := by simpa using h.1
      have he : 209 - (209 - n / 1) = n := by rw [Nat.div_one]; omega
      change -((-1 : ℝ)^(209-(209-n/1))*a _) = (-1 : ℝ)^n * -a _
      rw [he]
      ring
    · rw [dif_neg h]
      simp

private def signedCoeff (w n : ℕ) : Code :=
  C ((-1 : ℤ)^n) * packedCoeff w 1 n

private theorem repSigned (w : ℕ) (x : ℝ) (n : ℕ) :
    Rep w x (signedCoeff w n)
      ((reflected (fun i => ev x (coeff 1 i))).coeff n) := by
  rw [coeff_reflected]
  simpa [signedCoeff, mul_comm] using
    (repC w x ((-1 : ℤ)^n)).mul (repCoeff w x (.inl rfl) n)

private def productCheck (w n : ℕ) : Bool :=
  equal w (sumC (n+1) (fun i => signedCoeff w i.val * packedCoeff w 1 (n-i.val)))
    (packedCoeff w 2 n)

private theorem productCheck_ok (w : ℕ) (x : ℝ) (n : ℕ) (h : productCheck w n) :
    let p := stridePoly 210 1 (fun i => ev x (coeff 1 i))
    (reflected (fun i => ev x (coeff 1 i)) * p).coeff n = (stridePoly 210 2 (fun i => ev x (coeff 2 i))).coeff n := by
  dsimp only
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  exact (repSum _ _ (fun i => (repSigned w x i.val).mul
    (repCoeff w x (.inl rfl) (n-i.val)))).eq (repCoeff w x (.inr rfl) n) h

private theorem productChecks : allOn 0 421 (productCheck 225) = true := by decide +kernel

/-- The stride-two characteristic polynomial follows from multiplying the stride-one
polynomial by its value at the negative of the shift. -/
theorem stridePoly_product (x : ℝ) :
    let p := stridePoly 210 1 (fun i => ev x (coeff 1 i))
    reflected (fun i => ev x (coeff 1 i)) * p = stridePoly 210 2 (fun i => ev x (coeff 2 i)) := by
  dsimp only
  ext n
  by_cases hn : n < 421
  · exact productCheck_ok 225 x n (allOn_ok productChecks n (by omega) (by omega))
  · rw [coeff_stride_large 210 2 (by decide) _ _ (by omega), Polynomial.coeff_mul]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hn' := Finset.mem_antidiagonal.mp hi
    by_cases hl : 210 < i.1
    · rw [coeff_reflected, coeff_stride_large 210 1 (by decide) _ i.1 (by omega)]
      simp
    · rw [coeff_stride_large 210 1 (by decide) _ i.2 (by omega), mul_zero]

end Five.Packed
