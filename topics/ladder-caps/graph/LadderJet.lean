import LadderMarkTransfer
import CapCorrection
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LadderMark

open Polynomial

/-- Integer value, first derivative, and second derivative, with a common scale. -/
abbrev Jet := ℤ × ℤ × ℤ

def jscale (b : ℤ) (j : Jet) : Jet := (b*j.1, b*j.2.1, b*j.2.2)

def jmulX (a b : ℤ) (j : Jet) : Jet :=
  (a*j.1, b*j.1 + a*j.2.1, 2*b*j.2.1 + a*j.2.2)

/-- Multiply a jet by a monomial of degree at most two and add a
common scale of `b^2`. The three checked cases suffice for this transfer. -/
def jmonomial (a b : ℤ) (k : ℕ) (j : Jet) : Jet :=
  match k with
  | 0 => jscale (b*b) j
  | 1 => jscale b (jmulX a b j)
  | _ => jmulX a b (jmulX a b j)

def jlaguerre (j : Jet) : ℤ := j.2.1^2 - j.1*j.2.2

noncomputable def point (a b : ℤ) : ℝ := (a : ℝ) / (b : ℝ)

def JetRep (a b : ℤ) (m : ℝ) (j : Jet) (p : ℝ[X]) : Prop :=
  (j.1 : ℝ) = m * p.eval (point a b) ∧
  (j.2.1 : ℝ) = m * p.derivative.eval (point a b) ∧
  (j.2.2 : ℝ) = m * p.derivative.derivative.eval (point a b)

theorem jetRep_zero (a b : ℤ) (m : ℝ) : JetRep a b m 0 0 := by
  simp [JetRep]

theorem jetRep_one (a b : ℤ) : JetRep a b 1 (1,0,0) 1 := by
  simp [JetRep]

theorem jetRep_add {a b : ℤ} {m : ℝ} {i j : Jet} {p q : ℝ[X]}
    (hi : JetRep a b m i p) (hj : JetRep a b m j q) :
    JetRep a b m (i + j) (p + q) := by
  rcases hi with ⟨hi0, hi1, hi2⟩
  rcases hj with ⟨hj0, hj1, hj2⟩
  simp [JetRep, hi0, hi1, hi2, hj0, hj1, hj2, mul_add]

theorem jetRep_sub {a b : ℤ} {m : ℝ} {i j : Jet} {p q : ℝ[X]}
    (hi : JetRep a b m i p) (hj : JetRep a b m j q) :
    JetRep a b m (i - j) (p - q) := by
  rcases hi with ⟨hi0, hi1, hi2⟩
  rcases hj with ⟨hj0, hj1, hj2⟩
  simp [JetRep, hi0, hi1, hi2, hj0, hj1, hj2, mul_sub]

theorem jetRep_scale {a b c : ℤ} {m : ℝ} {j : Jet} {p : ℝ[X]}
    (hj : JetRep a b m j p) : JetRep a b ((c : ℝ)*m) (jscale c j) p := by
  rcases hj with ⟨h0, h1, h2⟩
  simp [JetRep, jscale, h0, h1, h2, mul_assoc]

theorem jetRep_mulX {a b : ℤ} {m : ℝ} {j : Jet} {p : ℝ[X]}
    (hb : b ≠ 0) (hj : JetRep a b m j p) :
    JetRep a b ((b : ℝ)*m) (jmulX a b j) (X * p) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rcases hj with ⟨h0, h1, h2⟩
  simp only [JetRep, jmulX, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h0, h1, h2,
    Polynomial.eval_mul, Polynomial.eval_X, derivative_mul, derivative_X, one_mul,
    derivative_add, Polynomial.eval_add]
  unfold point
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem jetRep_monomial {a b : ℤ} {m : ℝ} {j : Jet} {p : ℝ[X]} {k : ℕ}
    (hb : b ≠ 0) (hj : JetRep a b m j p) (hk : k ≤ 2) :
    JetRep a b ((b : ℝ)^2 * m) (jmonomial a b k j) (X ^ k * p) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl | rfl
  · simpa [jmonomial, pow_two] using (jetRep_scale (c := b * b) hj)
  · simpa [jmonomial, pow_two, mul_assoc] using
      (jetRep_scale (c := b) (jetRep_mulX hb hj))
  · simpa [jmonomial, pow_two, mul_assoc] using (jetRep_mulX hb (jetRep_mulX hb hj))

theorem jetRep_list_sum {ι : Type*} {a b : ℤ} {m : ℝ}
    (l : List ι) (j : ι → Jet) (p : ι → ℝ[X])
    (h : ∀ i ∈ l, JetRep a b m (j i) (p i)) :
    JetRep a b m (l.map j).sum (l.map p).sum := by
  induction l with
  | nil => simpa using jetRep_zero a b m
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact jetRep_add (h i (List.mem_cons_self ..))
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem jetRep_finset_sum {ι : Type*} {a b : ℤ} {m : ℝ}
    (l : Finset ι) (j : ι → Jet) (p : ι → ℝ[X])
    (h : ∀ i ∈ l, JetRep a b m (j i) (p i)) :
    JetRep a b m (∑ z ∈ l, j z) (∑ z ∈ l, p z) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using jetRep_zero a b m
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact jetRep_add (h i (Finset.mem_insert_self ..))
      (ih fun z hz => h z (Finset.mem_insert_of_mem hz))

theorem negative_of_jetRep {a b : ℤ} {m : ℝ} {j : Jet} {p : ℝ[X]}
    (hj : JetRep a b m j p) (hl : jlaguerre j < 0) :
    (p.derivative.eval (point a b)) ^ 2 -
      p.eval (point a b) * p.derivative.derivative.eval (point a b) < 0 := by
  rcases hj with ⟨h0, h1, h2⟩
  have hm : (jlaguerre j : ℝ) = m ^ 2 *
      ((p.derivative.eval (point a b)) ^ 2 -
       p.eval (point a b) * p.derivative.derivative.eval (point a b)) := by
    simp only [jlaguerre, Int.cast_sub, Int.cast_pow, Int.cast_mul, h0, h1, h2]
    ring
  have h : (jlaguerre j : ℝ) < 0 := by exact_mod_cast hl
  rw [hm] at h
  exact neg_of_mul_neg_right h (sq_nonneg m)

end LadderMark
