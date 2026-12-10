import BoxSharp
import BoxDet

namespace BoxShift

private theorem bernoulli_pow (A n : ℕ) :
    A ^ (n + 1) + (n + 1) * A ^ n ≤ (A + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (A ^ (n + 1) + (n + 1) * A ^ n) * (A + 1) := by
        rw [pow_succ A (n + 1), pow_succ A n]
        have hn := Nat.zero_le ((n + 1) * A ^ n)
        calc
          _ ≤ _ + (n + 1) * A ^ n := Nat.le_add_right _ _
          _ = _ := by ring
      _ ≤ (A + 1) ^ (n + 1) * (A + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

private theorem exponent_gap {C p B : ℕ} (hB : 1 < B) (hbelow : B ^ C < p ^ 2) :
    ∃ (a N : ℕ), a + 1 = 2 * N ∧ B ^ (C * N) < p ^ a := by
  let A := B ^ C
  let T := p * A
  let N := T + 1
  let a := 2 * T + 1
  have hA : 0 < A := Nat.pow_pos (by omega)
  have ha : a + 1 = 2 * N := by omega
  refine ⟨a, N, ha, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  calc
    p * B ^ (C * N) = p * A ^ N := by rw [pow_mul]
    _ = A ^ T * (p * A) := by unfold N; rw [pow_succ]; ring
    _ < A ^ T * (A + (T + 1)) :=
      Nat.mul_lt_mul_of_pos_left (show p * A < A + (T + 1) by omega) (Nat.pow_pos hA)
    _ = A ^ (T + 1) + (T + 1) * A ^ T := by rw [pow_succ]; ring
    _ ≤ (A + 1) ^ N := bernoulli_pow A T
    _ ≤ (p ^ 2) ^ N := Nat.pow_le_pow_left (show A + 1 ≤ p ^ 2 from hbelow) _
    _ = p * p ^ a := by rw [← pow_mul, ← ha, pow_succ, Nat.mul_comm (p ^ a) p]

/-- When the strict size bound holds, a fitting selection has weight cost below its
modulus budget. -/
theorem strict_budget {m D p B : ℕ} (hm : 2 ≤ m) (hD : 0 < D) (hB : 1 < B)
    (hbelow : B ^ capacity m D < p ^ 2) :
    ∃ (M : Finset (Exp m)) (h : Exp m → ℕ),
      Fits D M h ∧ 0 < weight M ∧ B ^ weight M < p ^ budget M h := by
  let C := capacity m D
  have hC : 0 < C := Nat.mul_pos (Nat.mul_pos hD (by omega)) (by omega)
  obtain ⟨a, N, ha, hgap⟩ := exponent_gap hB hbelow
  have hsharp : a * C < 2 * (C * N) := by
    calc
      a * C < (2 * N) * C := Nat.mul_lt_mul_of_pos_right (by omega) hC
      _ = _ := by ring
  obtain ⟨M, h, hfit, hw, hratio⟩ := sharp hm hD a (C * N) hsharp
  refine ⟨M, h, hfit, hw, ?_⟩
  have hcomp : (B ^ weight M) ^ a < (p ^ budget M h) ^ a := by
    calc
      _ = B ^ (a * weight M) := by rw [← pow_mul, Nat.mul_comm (weight M) a]
      _ < B ^ ((C * N) * budget M h) := Nat.pow_lt_pow_right hB hratio
      _ = (B ^ (C * N)) ^ budget M h := pow_mul _ _ _
      _ ≤ (p ^ a) ^ budget M h := Nat.pow_le_pow_left hgap.le _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a (budget M h)]
  exact lt_of_not_ge fun hle => (not_le_of_gt hcomp) (Nat.pow_le_pow_left hle _)

/-- When the strict size bound holds, actual triangular grid shifts attain a
positive determinant magnitude below the prescribed modulus power. -/
theorem det_gridMatrix_attain {m D p B : ℕ} (hm : 2 ≤ m) (hD : 0 < D)
    (hp : 1 < p) (hB : 1 < B) (hbelow : B ^ capacity m D < p ^ 2)
    {f : MvPolynomial (Fin m) ℤ} (hf : TopBox D f) :
    ∃ (t : ℕ) (M : Finset (Exp m)) (h : Exp m → ℕ),
      Fits D M h ∧ (∀ x ∈ M, h x ≤ t) ∧ 0 < weight M ∧
      0 < (gridMatrix D t M h f (p : ℤ) (B : ℤ)).det.natAbs ∧
      (gridMatrix D t M h f (p : ℤ) (B : ℤ)).det.natAbs < p ^ (t * M.card) := by
  obtain ⟨M, h, hfit, hw, hstrict⟩ := strict_budget hm hD hB hbelow
  let t := budget M h
  have ht : ∀ x ∈ M, h x ≤ t :=
    fun _ hx => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  have hbudget : budget M h ≤ t * M.card := by
    calc
      _ ≤ ∑ _x ∈ M, t := Finset.sum_le_sum ht
      _ = M.card * t := Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := Nat.mul_comm _ _
  have hdet : (gridMatrix D t M h f (p : ℤ) (B : ℤ)).det.natAbs =
      p ^ (t * M.card - budget M h) * B ^ weight M := by
    simp [det_gridMatrix hfit ht hf, Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨t, M, h, hfit, ht, hw, ?_, ?_⟩
  · rw [hdet]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  · calc
      _ = p ^ (t * M.card - budget M h) * B ^ weight M := hdet
      _ < p ^ (t * M.card - budget M h) * p ^ budget M h :=
        Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by omega))
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hbudget]

end BoxShift
