import Pure

noncomputable section
namespace Mixing
open Finset

variable {a b A B l x g : ℝ}

/-- Along a periodic orbit giving L uses of the second rule, followed by
one of the first, only the unfinished period contributes an error. -/
lemma periodic_formula {L : ℕ} (hx : x = 1-b^L*(1-a*x))
    (hg : A+l*x+(L : ℝ)*B = ((L : ℝ)+1)*g) (n : ℕ) :
    run a b (a*x) (gap L) n = 1-b^(n%(L+1))*(1-a*x) ∧
    money a b A B l (a*x) (gap L) n = n*g - (n%(L+1) : ℕ)*(g-B) := by
  induction n with
  | zero => simp [run, money]
  | succ n ih =>
    have h : n%(L+1) < L+1 := Nat.mod_lt _ (by omega)
    rw [run, money, ih.1, ih.2, Nat.cast_succ]
    by_cases h' : n%(L+1) = L
    · have hw : gap L n = true := by
        simp [gap, mod_step n L, h']
      rw [hw, mod_step n L, h', Nat.mod_self]
      simp only [step, fee, ite_true, pow_zero, Nat.cast_zero]
      constructor
      · rw [← hx]
        ring
      · rw [← hx]
        linarith
    · have hm : (n+1)%(L+1) = n%(L+1)+1 := by
        rw [mod_step, Nat.mod_eq_of_lt (show n%(L+1)+1 < L+1 by omega)]
      have hw : gap L n = false := by simp [gap, hm]
      rw [hw, hm, pow_succ, Nat.cast_succ]
      simp only [step, fee, Bool.false_eq_true, ite_false]
      constructor <;> ring

lemma periodic_wins (ha : |a| < 1) (hb : |b| < 1) {L : ℕ}
    (hx : x = 1-b^L*(1-a*x)) (hg : A+l*x+(L : ℝ)*B = ((L : ℝ)+1)*g)
    {H : ℝ} (hu : ∀ v n, money a b A B l 0 v n ≤ n*g+H) :
    Wins (money a b A B l 0) SimpleWord := by
  apply wins_point (p := a*x) ha hb (show SimpleWord (gap L) from Or.inr ⟨L, rfl⟩) (E := (L : ℝ)*|g-B|) _ hu
  intro n
  rw [(periodic_formula hx hg n).2]
  have hh : n%(L+1) < L+1 := Nat.mod_lt _ (by omega)
  have hs : (↑(n%(L+1)) : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ hh
  exact sub_le_sub_left ((mul_le_mul_of_nonneg_left (le_abs_self (g-B))
    (Nat.cast_nonneg (α := ℝ) (n%(L+1)))).trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))) _

end Mixing
end
