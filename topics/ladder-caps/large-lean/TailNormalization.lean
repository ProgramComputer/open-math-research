import TailBounds

namespace MarkedTail
/-- Coefficient equations for the unscaled rational generating function, over the reals.
The scaling 1022062472 multiplies the denominator times the unknown series. -/
def RawTailEquations (h : ℕ → ℝ) : Prop :=
  (1022062472 * ((279841) * h 0) = 17087827721671) ∧
  (1022062472 * ((279841) * h 1 + (-24334) * h 0) = 4131108827463) ∧
  (1022062472 * ((279841) * h 2 + (-24334) * h 1 + (-47610) * h 0) = 469677578693) ∧
  (1022062472 * ((279841) * h 3 + (-24334) * h 2 + (-47610) * h 1 + (-8993) * h 0) = -89868795758) ∧
  (1022062472 * ((279841) * h 4 + (-24334) * h 3 + (-47610) * h 2 + (-8993) * h 1 + (1495) * h 0) = -22885968829) ∧
  (1022062472 * ((279841) * h 5 + (-24334) * h 4 + (-47610) * h 3 + (-8993) * h 2 + (1495) * h 1 + (437) * h 0) = 1507856310) ∧
  (1022062472 * ((279841) * h 6 + (-24334) * h 5 + (-47610) * h 4 + (-8993) * h 3 + (1495) * h 2 + (437) * h 1 + (-44) * h 0) = -256018014) ∧
  (∀ k, (279841) * h (k + 7) + (-24334) * h (k + 6) + (-47610) * h (k + 5) + (-8993) * h (k + 4) + (1495) * h (k + 3) + (437) * h (k + 2) + (-44) * h (k + 1) + (2) * h (k + 0) = 0)

theorem normalized_eq (h : ℕ → ℝ) (H : RawTailEquations h) (n : ℕ) :
    (101 / 50 : ℝ)^n * h n = (a n : ℝ) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,rec⟩ := H
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 7
    · interval_cases n <;> norm_num [a, states, initial, step] <;> linarith
    obtain ⟨k,rfl⟩ : ∃ k, n = k+7 := ⟨n-7, by omega⟩
    rw [rec7]
    push_cast
    rw [← ih k (by omega)]
    rw [← ih (k+1) (by omega)]
    rw [← ih (k+2) (by omega)]
    rw [← ih (k+3) (by omega)]
    rw [← ih (k+4) (by omega)]
    rw [← ih (k+5) (by omega)]
    rw [← ih (k+6) (by omega)]
    simp only [pow_add]
    linear_combination ((101/50 : ℝ)^k * (101/50)^7 / 279841) * rec k

theorem raw_tail_lower (h : ℕ → ℝ) (H : RawTailEquations h) (j : ℕ) :
    (1/20 : ℝ) ≤ (101/50 : ℝ)^(6+j) * h (6+j) := by
  rw [normalized_eq h H]
  have hr : (((1 / 20 : ℚ) : ℝ)) ≤ ((a (6+j) : ℚ) : ℝ) := by
    exact_mod_cast (lower j).1
  norm_num at hr ⊢
  exact hr

#print axioms normalized_eq
#print axioms raw_tail_lower
end MarkedTail
