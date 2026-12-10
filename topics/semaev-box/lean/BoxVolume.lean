import BoxStatement
import BoxRank
import BoxCharge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped BigOperators

namespace BoxShift

private theorem det_scaledShiftMatrix {m t : ℕ} (M : Finset (Exp m))
    (f : MvPolynomial (Fin m) ℤ) (u : ↥M → Exp m) (k : ↥M → ℕ)
    (ht : ∀ s, k s ≤ t) (p B : ℕ) :
    (scaledShiftMatrix t M f u k p B).det =
      (p : ℤ) ^ (t * M.card - ∑ s, k s) * (shiftCoefficientMatrix M f u k).det *
        (B : ℤ) ^ weight M := by
  classical
  let A := shiftCoefficientMatrix M f u k
  let rowFactor (s : ↥M) := (p : ℤ) ^ (t - k s)
  let colFactor (x : ↥M) := (B : ℤ) ^ (∑ i, x.val i)
  have hmatrix : scaledShiftMatrix t M f u k p B =
      Matrix.diagonal rowFactor * A * Matrix.diagonal colFactor := by
    ext s x
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have hrows : ∑ s : ↥M, (t - k s) = t * M.card - ∑ s, k s := by
    rw [Finset.sum_tsub_distrib _ (fun s _ => ht s), Finset.sum_const_nat (fun _ _ => rfl)]
    rw [Finset.card_univ, Fintype.card_coe, Nat.mul_comm M.card t]
  have hcols : (∑ x : ↥M, ∑ i, x.val i) = weight M := by
    rw [Finset.univ_eq_attach M, Finset.sum_attach M (fun x => ∑ i, x i)]
    rfl
  rw [hmatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  change (∏ s : ↥M, (p : ℤ) ^ (t - k s)) * A.det * (∏ x : ↥M, (B : ℤ) ^ (∑ i, x.val i)) = _
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hrows, hcols]

/-- The nonzero determinant of a square selection with arbitrary box shifts
is at least the modulus target at and above the exponent threshold. -/
theorem natAbs_det_scaledShiftMatrix_ge {m D t : ℕ} (M : Finset (Exp m))
    (f : MvPolynomial (Fin m) ℤ) (hf : ∀ a ∈ f.support, ∀ i, a i ≤ D)
    (u : ↥M → Exp m) (k : ↥M → ℕ) (ht : ∀ s, k s ≤ t)
    (hbox : ∀ s y, (∀ i, u s i ≤ y i ∧ y i ≤ u s i + D * k s) → y ∈ M)
    {p B : ℕ} (_hp : 1 < p) (hB : 1 < B) (hthreshold : p ^ 2 ≤ B ^ capacity m D)
    (hne : (scaledShiftMatrix t M f u k p B).det ≠ 0) :
    p ^ (t * M.card) ≤ (scaledShiftMatrix t M f u k p B).det.natAbs := by
  classical
  let A := shiftCoefficientMatrix M f u k
  let K := ∑ s, k s
  let T := t * M.card
  have hdet := det_scaledShiftMatrix M f u k ht p B
  have hA : A.det ≠ 0 := by
    intro hzero
    apply hne
    rw [hdet]
    change (p : ℤ) ^ (T - K) * A.det * (B : ℤ) ^ weight M = 0
    rw [hzero, mul_zero, zero_mul]

  -- A nonzero integer determinant gives independent rational polynomial rows.
  let c := Int.castRingHom ℚ
  let g := MvPolynomial.map c f
  let Aq := c.mapMatrix A
  have hAq : Aq.det ≠ 0 := by
    change (c.mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    intro h
    have hc : Function.Injective c := Int.cast_injective (α := ℚ)
    exact hA (hc (h.trans (map_zero c).symm))
  have hrows : LinearIndependent ℚ Aq.row := by
    apply Matrix.vecMul_injective_iff.mp
    exact Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det Aq).2 (isUnit_iff_ne_zero.2 hAq))
  let C := LinearMap.pi (fun x : ↥M => MvPolynomial.lcoeff ℚ (expMon x.val))
  have hcoeff : C ∘ (fun s => shift g (u s) (k s)) = Aq.row := by
    funext s x
    have hmap : MvPolynomial.map c (shift f (u s) (k s)) = shift g (u s) (k s) := by
      simp [shift, MvPolynomial.map_monomial, g]
    change MvPolynomial.coeff (expMon x.val) (shift g (u s) (k s)) =
      c (MvPolynomial.coeff (expMon x.val) (shift f (u s) (k s)))
    rw [← hmap, MvPolynomial.coeff_map]
  have hli : LinearIndependent ℚ (fun s => shift g (u s) (k s)) := by
    apply LinearIndependent.of_comp C
    rwa [hcoeff]
  have hg : ∀ a ∈ g.support, ∀ i, a i ≤ D :=
    fun a ha i => hf a (MvPolynomial.support_map_subset c f ha) i
  have hbudget : capacity m D * K ≤ 2 * weight M :=
    independent_shift_upper (upper m D) M g hg u k hbox hli

  -- Compare the base powers by squaring both sides.
  have hpower : p ^ K ≤ B ^ weight M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      (p ^ K) ^ 2 = (p ^ 2) ^ K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm K 2]
      _ ≤ (B ^ capacity m D) ^ K := Nat.pow_le_pow_left hthreshold K
      _ = B ^ (capacity m D * K) := by rw [pow_mul]
      _ ≤ B ^ (2 * weight M) := Nat.pow_le_pow_right (Nat.zero_lt_one.trans hB) hbudget
      _ = (B ^ weight M) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 (weight M)]
  have hconst : (∑ _ : ↥M, t) = T := by simp [T, Nat.mul_comm]
  have hdepth : K ≤ T := hconst ▸ Finset.sum_le_sum (fun s _ => ht s)
  have hdetabs : 1 ≤ A.det.natAbs := Int.natAbs_pos.mpr hA
  calc
    p ^ T = p ^ (T - K) * p ^ K := by rw [← pow_add, Nat.sub_add_cancel hdepth]
    _ ≤ p ^ (T - K) * 1 * B ^ weight M := by
      rw [mul_one]
      exact Nat.mul_le_mul_left _ hpower
    _ ≤ p ^ (T - K) * A.det.natAbs * B ^ weight M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdetabs)
    _ = _ := by
      rw [hdet]
      change _ = ((p : ℤ) ^ (T - K) * A.det * (B : ℤ) ^ weight M).natAbs
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

end BoxShift
