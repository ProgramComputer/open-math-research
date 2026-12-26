import NData
import Mathlib.Algebra.BigOperators.Fin

/-!
Three-dimensional data with a unit last gradient and initial norm below D.

The integers below encode `norm-lower.json`. Positions and gradients have
common denominator R. Values have denominator 2R². Clearing denominators
turns every interpolation comparison and step update into an integer test.
-/

noncomputable section
namespace Stationarity
open Average

namespace Witness

private abbrev Z := Fin 3 → ℤ
private def R : ℤ := 32355000000000000000

private def row (a b c : ℤ) (j : Fin 3) : ℤ :=
  match j.val with
  | 0 => a
  | 1 => b
  | _ => c

private def position : ℕ → Z
  | 0 => row 186012492315492939299 (-7765871679892000) (-52901031083080500)
  | 1 => row 135682495872273050547 (-28441220488944000) (-9872101760176500)
  | 2 => row 76364999045502740496 3284095594968000 (-12158838993402000)
  | 3 => row 32355000000000000000 0 0
  | _ => 0

private def gradient : ℕ → Z
  | 0 => row 32354997713498499912 13291295662962000 (-27661454564724000)
  | 1 => row 32354998269147441846 (-17304717863952000) 1247311218123000
  | 2 => row 32354999298278599608 2414381117364000 (-8938860159771000)
  | 3 => row 32355000000000000000 0 0
  | _ => 0

private def value : ℕ → ℤ
  | 0 => 10990023428446702786347307398828817675632
  | 1 => 7733168583903845354283290082251974091808
  | 2 => 3894733148966948104937232163066295897472
  | 3 => 1046846025000000000000000000000000000000
  | _ => 0

private def stride : ℕ → ℤ
  | 0 => 20132
  | 1 => 23727
  | _ => 17604

private def prod (p q : Z) : ℤ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2

private def lhs (i j : ℕ) : ℤ :=
  2 * prod (gradient j) (position i - position j) +
  prod (gradient i - gradient j) (gradient i - gradient j)

private lemma updates : ∀ (i : Fin 3) (k : Fin 3),
    12942 * position (i.val + 1) k =
      12942 * position i.val k - stride i.val * gradient i.val k := by
  decide +kernel

private lemma pairs : ∀ i j : Fin 5,
    lhs i.val j.val ≤ value i.val - value j.val := by
  decide +kernel

private def real (p : Z) : V 3 := fun j => p j

private lemma real_sub (p q : Z) : real (p-q) = real p - real q := by
  funext j
  simp [real]

private lemma real_prod (p q : Z) : (prod p q : ℝ) = dot (real p) (real q) := by
  simp [prod, dot, real, Fin.sum_univ_three]

private def X (i : ℕ) : V 3 := (R : ℝ)⁻¹ • real (position i)
private def P (i : ℕ) : V 3 := (R : ℝ)⁻¹ • real (gradient i)
private def F (i : ℕ) : ℝ := value i / (2 * (R : ℝ) ^ 2)

private lemma comparisons : Data X P F := by
  intro i j
  have a := (Int.cast_le (R := ℝ)).mpr (pairs i j)
  unfold lhs at a
  push_cast at a
  rw [real_prod, real_prod, real_sub, real_sub] at a
  simp only [C, X, P, F, ← smul_sub, Average.sq, dm, md]
  norm_num [R] at a ⊢
  linarith only [a]

private lemma step (i : Fin 3) :
    X (i.val + 1) = X i.val - ((stride i.val : ℝ) / 12942) • P i.val := by
  funext k
  have a := congrArg (fun n : ℤ => (n : ℝ)) (updates i k)
  push_cast at a
  simp only [X, P, real, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  norm_num [R]
  linarith only [a]

private lemma history : History X P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext k
    simp [X, real, position]
  · funext k
    simp [P, real, gradient]
  · simpa [stride, show (20132 : ℝ) / 12942 = 14 / 9 by norm_num] using step 0
  · simpa [stride, show (23727 : ℝ) / 12942 = 11 / 6 by norm_num] using step 1
  · simpa [stride, show (17604 : ℝ) / 12942 = 978 / 719 by norm_num] using step 2

private lemma radius : Average.sq (X 0) < D ^ 2 := by
  have a : prod (position 0) (position 0) < (186012500000000000000 : ℤ) ^ 2 := by
    decide +kernel
  have t := (Int.cast_lt (R := ℝ)).mpr a
  rw [real_prod] at t
  simp only [X, Average.sq, dm, md]
  norm_num [R, D] at t ⊢
  linarith only [t]

private lemma unit : Average.sq (P 3) = 1 := by
  have a : prod (gradient 3) (gradient 3) = R ^ 2 := by decide +kernel
  have t := congrArg (fun n : ℤ => (n : ℝ)) a
  simp only [real_prod, Int.cast_pow] at t
  simp only [P, Average.sq, dm, md, t]
  norm_num [R]

end Witness

open Witness in
theorem lower : ∃ (x g : ℕ → V 3) (v : ℕ → ℝ),
    History x g ∧ Data x g v ∧ Average.sq (x 0) < D ^ 2 ∧ Average.sq (g 3) = 1 :=
  ⟨X, P, F, history, comparisons, radius, unit⟩

end Stationarity
