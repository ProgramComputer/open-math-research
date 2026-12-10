import BoxDefinitions

/-! Separate problem specification. No import depends on the proposed solution. -/
namespace BoxShift

/-- The unscaled integer coefficient matrix for shifts indexed by the column set. -/
noncomputable def shiftCoefficientMatrix {m : ℕ} (M : Finset (Exp m))
    (f : MvPolynomial (Fin m) ℤ) (u : ↥M → Exp m) (k : ↥M → ℕ) : Matrix ↥M ↥M ℤ :=
  fun s x => MvPolynomial.coeff (expMon x.val) (shift f (u s) (k s))

/-- Scale each row by its modulus power and each column by its total-degree weight. -/
noncomputable def scaledShiftMatrix {m : ℕ} (t : ℕ) (M : Finset (Exp m))
    (f : MvPolynomial (Fin m) ℤ) (u : ↥M → Exp m) (k : ↥M → ℕ) (p B : ℕ) :
    Matrix ↥M ↥M ℤ :=
  fun s x => (p : ℤ) ^ (t - k s) * shiftCoefficientMatrix M f u k s x *
    (B : ℤ) ^ (∑ i, x.val i)

/-- A square selection passes the strict determinant comparison. Every
integer point in each shifted degree box must be budgeted as a column. -/
def Passes {m : ℕ} (D p H : ℕ) (f : MvPolynomial (Fin m) ℤ) : Prop :=
  ∃ (t : ℕ) (M : Finset (Exp m)) (u : ↥M → Exp m) (k : ↥M → ℕ),
    (∀ s, k s ≤ t) ∧
    (∀ s y, (∀ i, u s i ≤ y i ∧ y i ≤ u s i + D * k s) → y ∈ M) ∧
    0 < (scaledShiftMatrix t M f u k p H).det.natAbs ∧
    (scaledShiftMatrix t M f u k p H).det.natAbs < p ^ (t * M.card)

/-- The exponent comparison and the actual integer determinant criterion. -/
def claim : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    Upper m (2^(m-1)) ∧ Sharp m (2^(m-1)) ∧
    ∀ (A B c : ℤ) (p H : ℕ), 1 < p → 1 < H →
      (Passes (2^(m-1)) p H (Semaev.polynomial m A B c) ↔
        H ^ (2^(m-1) * m * (m+1)) < p^2)

/-- SEC 2 v2.0, §2.4.1. Only the modulus and the curve equation enter. -/
def secpModulus : ℕ := 2^256 - 2^32 - 977

def secpClaim : Prop :=
  ∀ (m H : ℕ) (c : ℤ), 2 ≤ m → secpModulus ≤ H^m →
    ¬ Passes (2^(m-1)) secpModulus H (Semaev.polynomial m 0 7 c)

end BoxShift
