import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The binary quadratic resultant, expanded against an arbitrary test on
monomials. The two exponent slots refer to X and T in the quadratic
(X²+T²)Y² + XT Y + X²T² + a₆. -/
namespace Semaev
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Bi (V : Type*) := ℕ → ℕ → V

def timesA (g : Bi V) : Bi V := fun x t => g (x+2) t + g x (t+2)
def timesB (g : Bi V) : Bi V := fun x t => g (x+1) (t+1)
def timesC (a : K) (g : Bi V) : Bi V := fun x t => g (x+2) (t+2) + a • g x t

def timesPow (op : Bi V → Bi V) : ℕ → Bi V → Bi V
  | 0, g => g
  | d+1, g => timesPow op d (op g)

/-- For positive j, this is the jth power sum of the two scaled roots.
In characteristic two the zeroth power sum vanishes. -/
def lucas (a : K) : ℕ → Bi V → V
  | 0, _ => 0
  | 1, g => g 1 1
  | d+2, g => lucas a (d+1) (timesB g) + lucas a d (timesA (timesC a g))

/-- Quadratic Poisson formula. For i < j the entry is
A^(D-j) C^i L_(j-i). For i = j the entry is A^(D-i) C^i. -/
def quad (a : K) (D i j : ℕ) (g : Bi V) : V :=
  if i ≤ j then
    let h := timesPow timesA (D-j) (timesPow (timesC a) i g)
    if i = j then h 0 0 else lucas a (j-i) h
  else 0

abbrev Test (m : ℕ) (V : Type*) := (Fin m → ℕ) → ℕ → V

/-- Pair two terms of the previous polynomial in Y and introduce the
new abscissa as the first variable. -/
def pair (a : K) {m : ℕ} (D : ℕ) (F : Test (m+1) V)
    (e : Fin m → ℕ) (i : ℕ) (f : Fin m → ℕ) (j : ℕ) : V :=
  quad a D i j (fun x t => F (Fin.cons x (fun b => e b + f b)) t)

/-- Expanded binary Semaev polynomial S_(m+1), starting with S₂ = X + T.
The value at m = 0 is unused. -/
def fold (a : K) : (m : ℕ) → Test m V → V
  | 0, _ => 0
  | 1, F => F (fun _ => 1) 0 + F (fun _ => 0) 1
  | m+2, F => fold a (m+1) fun e i =>
      fold a (m+1) (pair a (2^m) F e i)

def Box (d : ℕ) (g : Bi V) : Prop := ∀ x t, x ≤ 2*d → t ≤ 2*d → g x t = 0

theorem Box.A {d : ℕ} {g : Bi V} (h : Box (d+1) g) : Box d (timesA g) := by
  intro x t hx ht
  rw [timesA, h _ _ (by omega) (by omega), h _ _ (by omega) (by omega), add_zero]

theorem Box.B {d : ℕ} {g : Bi V} (h : Box (d+1) g) : Box d (timesB g) := by
  intro x t hx ht
  exact h _ _ (by omega) (by omega)

theorem Box.C (a : K) {d : ℕ} {g : Bi V} (h : Box (d+1) g) : Box d (timesC a g) := by
  intro x t hx ht
  rw [timesC, h _ _ (by omega) (by omega), h _ _ (by omega) (by omega), smul_zero, add_zero]

theorem Box.pow {op : Bi V → Bi V} (ho : ∀ {d} {g : Bi V}, Box (d+1) g → Box d (op g))
    {d k : ℕ} {g : Bi V} (h : Box (d+k) g) : Box d (timesPow op k g) := by
  induction k generalizing g with
  | zero => exact h
  | succ k ih => exact ih (ho h)

theorem lucas_zero (a : K) (d : ℕ) (g : Bi V) (h : Box d g) : lucas a d g = 0 := by
  induction d using Nat.twoStepInduction generalizing g with
  | zero => rfl
  | one => exact h 1 1 (by decide) (by decide)
  | more d ih ih' => rw [lucas, ih' _ h.B, ih _ (h.C a).A, add_zero]

theorem quad_zero (a : K) {D i j : ℕ} {g : Bi V} (hj : j ≤ D) (h : Box D g) :
    quad a D i j g = 0 := by
  unfold quad
  split
  · rename_i hij
    have hc := Box.pow (Box.C a) (d := D-i) (k := i) (g := g) (by rwa [Nat.sub_add_cancel (by omega : i ≤ D)])
    have ha := Box.pow Box.A (d := j-i) (k := D-j) (g := timesPow (timesC a) i g)
      (by rwa [show j-i+(D-j) = D-i by omega])
    dsimp only
    split
    · exact ha 0 0 (by omega) (by omega)
    · exact lucas_zero a _ _ ha
  · rfl
end Semaev

namespace Semaev
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem powersA_corner (d : ℕ) (g : Bi V) (x t : ℕ)
    (h : ∀ i j, i + 1 < x + 2*d → j ≤ t + 2*d → g i j = 0) :
    timesPow timesA d g x t = g (x + 2*d) t := by
  induction d generalizing g with
  | zero => simp [timesPow]
  | succ d ih =>
    rw [timesPow, ih (timesA g) (by
      intro i j hi hj
      rw [timesA, h _ _ (by omega) (by omega), h _ _ (by omega) (by omega), add_zero])]
    rw [timesA, h (x+2*d) _ (by omega) (by omega), add_zero,
      show x + 2*d + 2 = x + 2*(d+1) by omega]

def Small {m : ℕ} (D : ℕ) (e : Fin m → ℕ) : Prop :=
  (∀ b, e b ≤ D) ∧ ∃ b, e b + 1 < D

def Discards {m : ℕ} (D : ℕ) (F : Test m V) : Prop :=
  ∀ e j, Small D e → j ≤ D → F e j = 0

theorem pair_discards (a : K) {m D : ℕ} {F : Test (m+1) V} (h : Discards (2*D) F)
    {e f : Fin m → ℕ} {i j : ℕ} (hj : j ≤ D)
    (he : ∀ b, e b ≤ D) (hf : ∀ b, f b ≤ D) (hs : Small D e ∨ Small D f) :
    pair a D F e i f j = 0 := by
  apply quad_zero a hj
  intro x t hx ht
  refine h _ _ ⟨?_, ?_⟩ ht
  · intro b
    cases b using Fin.cases with
    | zero => simpa using hx
    | succ b => simp only [Fin.cons_succ]; have := he b; have := hf b; omega
  · rcases hs with ⟨_,b,hb⟩|⟨_,b,hb⟩
    · exact ⟨b.succ, by simp only [Fin.cons_succ]; have := hf b; omega⟩
    · exact ⟨b.succ, by simp only [Fin.cons_succ]; have := he b; omega⟩

theorem pair_corners (a : K) {m D : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ D)
    {F : Test (m+1) V} (h : Discards (2*D) F) :
    pair a D F (fun _ => D) 0 (fun _ => D) 0 +
      pair a D F (fun _ => D) 0 (fun _ => D-1) 1 +
     (pair a D F (fun _ => D-1) 1 (fun _ => D) 0 +
      pair a D F (fun _ => D-1) 1 (fun _ => D-1) 1) =
     F (fun _ => 2*D) 0 + F (fun _ => 2*D-1) 1 := by
  have vanish : ∀ (w : Fin m → ℕ), (∀ b, w b ≤ 2*D) →
      ∀ x t, x+1 < 2*D → t ≤ 2*D → F (Fin.cons x w) t = 0 := by
    intro w hw x t hx ht
    refine h _ _ ⟨?_, ⟨0,by simpa using hx⟩⟩ ht
    intro b
    cases b using Fin.cases with
    | zero => simp; omega
    | succ b => simpa using hw b
  have e11 : pair a D F (fun _ => D-1) 1 (fun _ => D-1) 1 = 0 := by
    apply quad_zero a hd
    intro x t hx ht
    refine h _ _ ⟨?_, ⟨(⟨0,hm⟩ : Fin m).succ, ?_⟩⟩ ht
    · intro b
      cases b using Fin.cases with
      | zero => simpa using hx
      | succ b => simp; omega
    · rw [Fin.cons_succ]
      change (D-1) + (D-1) + 1 < 2*D
      omega
  rw [e11]
  simp only [pair, quad, le_refl, ↓reduceIte, Nat.zero_le, Nat.sub_zero, (by decide : ¬ (1:ℕ) ≤ 0),
    Nat.zero_ne_one, lucas, timesPow, add_zero]
  rw [powersA_corner D _ 0 0 (by intro i j hi hj; apply vanish _ (by intro; omega) _ _ <;> omega),
      powersA_corner (D-1) _ 1 1 (by intro i j hi hj; apply vanish _ (by intro; omega) _ _ <;> omega)]
  congr 2 <;> funext b <;> cases b using Fin.cases <;> simp <;> omega

theorem fold_corner (a : K) (m : ℕ) (hm : 1 ≤ m) (F : Test m V)
    (h : Discards (2^(m-1)) F) :
    fold a m F = F (fun _ => 2^(m-1)) 0 + F (fun _ => 2^(m-1)-1) 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      let D := 2^m
      have hd : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
      have hh : Discards (2*D) F := by simpa [D, pow_succ, Nat.mul_comm] using h
      have step := ih (by omega)
      simp only [Nat.add_sub_cancel] at step ⊢
      rw [fold, step]
      · rw [step, step, pow_succ, Nat.mul_comm (2^m)]
        · exact pair_corners a (by omega) hd hh
        · intro e j he hj
          exact pair_discards a hh hj (by intro; exact Nat.sub_le _ _) he.1 (.inr he)
        · intro e j he hj
          exact pair_discards a hh hj (by intro; exact le_rfl) he.1 (.inr he)
      · intro e i he hi
        dsimp only
        rw [step]
        · rw [pair_discards a hh (Nat.zero_le _) he.1 (by intro; exact le_rfl) (.inl he),
            pair_discards a hh hd he.1 (by intro; exact Nat.sub_le _ _) (.inl he), add_zero]
        · intro f j hf hj
          exact pair_discards a hh hj he.1 hf.1 (.inl he)
end Semaev
