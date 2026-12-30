import RegularClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Mixing
open Finset

def bit (w : Policy) (i : ℕ) : ℝ := if w i then 1 else 0
def X (w : Policy) (n : ℕ) : ℝ := count w 0 n
def flip (w : Policy) : Policy := fun i => !(w i)

lemma count_le (w : Policy) (i k : ℕ) : count w i k ≤ k := by
  induction k with
  | zero => simp [count]
  | succ k ih => simp only [count]; split <;> omega

lemma cnt_succ (w : Policy) (i k : ℕ) :
    (count w i (k+1) : ℝ) = (count w i k : ℝ) + bit w (i+k) := by
  simp [count, bit]

lemma cnt_left (w : Policy) (i k : ℕ) :
    count w i (k+1) = count w (i+1) k + if w i then 1 else 0 := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    conv_rhs => rw [count]
    rw [count, ih, show i + (k+1) = i+1+k by omega]
    omega

lemma X_le (w : Policy) (n : ℕ) : X w n ≤ n := by
  unfold X
  exact_mod_cast count_le w 0 n

lemma X_nn (w : Policy) (n : ℕ) : 0 ≤ X w n := by
  unfold X
  positivity

lemma X_succ (w : Policy) (n : ℕ) : X w (n+1) = X w n + bit w n := by
  simpa [X] using cnt_succ w 0 n

lemma floor_error {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    (⌊(i : ℝ)*t⌋₊ : ℝ) ≤ i*t ∧ (i : ℝ)*t < ⌊(i : ℝ)*t⌋₊+1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

lemma mech_counts {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (i k : ℕ) :
    |(count (mech t) i k : ℝ) - (k : ℝ)*t| < 1 := by
  have h : count (mech t) i k + ⌊(i : ℝ)*t⌋₊ = ⌊((i+k : ℕ) : ℝ)*t⌋₊ := by
    induction k with
    | zero => simp [count]
    | succ k ih =>
      have ha := floor_error ht (i+k)
      have hb := floor_error ht (i+k+1)
      have h1 : ⌊((i+k : ℕ) : ℝ)*t⌋₊ ≤ ⌊((i+k+1 : ℕ) : ℝ)*t⌋₊ := by
        apply Nat.floor_mono
        push_cast
        linarith
      have h2 : ⌊((i+k+1 : ℕ) : ℝ)*t⌋₊ ≤ ⌊((i+k : ℕ) : ℝ)*t⌋₊+1 := by
        have h3 : (⌊((i+k+1 : ℕ) : ℝ)*t⌋₊ : ℝ) < (⌊((i+k : ℕ) : ℝ)*t⌋₊ : ℝ)+2 := by
          rw [Nat.cast_add (i+k) 1, Nat.cast_one] at hb ⊢
          linarith
        have : ⌊((i+k+1 : ℕ) : ℝ)*t⌋₊ < ⌊((i+k : ℕ) : ℝ)*t⌋₊+2 := by exact_mod_cast h3
        omega
      rw [count, ← Nat.add_assoc]
      simp only [mech, decide_eq_true_eq, ← Nat.cast_succ, Nat.succ_eq_add_one]
      split <;> omega
  have h' : (count (mech t) i k : ℝ) + (⌊(i : ℝ)*t⌋₊ : ℝ) =
      (⌊((i+k : ℕ) : ℝ)*t⌋₊ : ℝ) := by exact_mod_cast h
  have ha := floor_error ht i
  have hb := floor_error ht (i+k)
  rw [Nat.cast_add] at hb h'
  rw [abs_lt]
  constructor <;> linarith

lemma regular_mech {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Regular (mech t) :=
  ⟨t, ht, ht', mech_counts ht ht'⟩

def gap (L : ℕ) : Policy := fun i => decide ((i+1)%(L+1) = 0)

lemma mod_step (i L : ℕ) : (i+1)%(L+1) = (i%(L+1)+1)%(L+1) := by
  simp

lemma gap_count (i k L : ℕ) :
    count (gap L) i k * (L+1) + (i+k)%(L+1) = i%(L+1)+k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [count, Nat.add_mul, ← Nat.add_assoc]
    have h : (i+k)%(L+1) < L+1 := Nat.mod_lt _ (by omega)
    simp only [gap, decide_eq_true_eq, mod_step (i+k) L]
    by_cases h' : (i+k)%(L+1)+1 = L+1
    · rw [h', Nat.mod_self]
      simp
      omega
    · rw [Nat.mod_eq_of_lt (show (i+k)%(L+1)+1 < L+1 by omega)]
      simp
      omega

def SimpleWord (w : Policy) : Prop :=
  w = (fun _ => false) ∨ ∃ L, w = gap L

lemma simple_pure (c : Bool) : SimpleWord (fun _ => c) := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr ⟨0, by funext i; simp [gap, Nat.mod_one]⟩

end Mixing
end
