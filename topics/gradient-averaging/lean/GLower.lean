import GUpper
import GExtend
import Mathlib.Algebra.BigOperators.Fin

/-!
A three-dimensional lower witness for the last-iterate score.

The initial point, steps, gradients and values come from `coordinates.json`.
The position rows store the resulting iterates with denominator 99 D.
The gradients and values use D. Site 4 is the origin with zero gradient
and value.
We check every update and every interpolation inequality in integers,
then transfer both checks to the real coordinates.
-/

noncomputable section
namespace Average
namespace Witness

private abbrev Z := Fin 3 → ℤ
private def D : ℤ := 10000000

private def row (a b c : ℤ) (j : Fin 3) : ℤ :=
  match j.val with
  | 0 => a
  | 1 => b
  | _ => c

private def position : ℕ → Z
  | 0 => row 990000000 0 0
  | 1 => row 720439016 (-395006612) 0
  | 2 => row 602301488 (-112987292) (-173352960)
  | 3 => row 491641124 (-137908940) (-137687364)
  | _ => 0

private def gradient : ℕ → Z
  | 0 => row 1750396 2564978 0
  | 1 => row 546933 (-1305645) 802560
  | 2 => row 1024633 230756 (-330237)
  | 3 => row 887827 (-46729) (-549383)
  | _ => 0

private def value : ℕ → ℤ
  | 0 => 1268244
  | 1 => 786560
  | 2 => 594249
  | 3 => 469200
  | _ => 0

private def stride : ℕ → ℤ
  | 0 => 154
  | 1 => 216
  | _ => 108

private def prod (p q : Z) : ℤ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2

private def lhs (i j : ℕ) : ℤ :=
  2 * prod (gradient j) (position i - position j) +
  99 * prod (gradient i - gradient j) (gradient i - gradient j)

private lemma updates : ∀ (i : Fin 3) (k : Fin 3),
    position (i.val + 1) k = position i.val k - stride i.val * gradient i.val k := by
  decide +kernel

/-- Multiply each inequality by 198 D² to clear both denominators. -/
private lemma pairs : ∀ i j : Fin 5,
    lhs i.val j.val ≤ 198 * D * (value i.val - value j.val) := by
  decide +kernel

private def real (p : Z) : V 3 := fun j => p j

private lemma real_sub (p q : Z) : real (p-q) = real p - real q := by
  funext j
  simp [real]

private lemma real_prod (p q : Z) : (prod p q : ℝ) = dot (real p) (real q) := by
  simp [prod, dot, real, Fin.sum_univ_three]

private def X (i : ℕ) : V 3 := (99 * (D : ℝ))⁻¹ • real (position i)
private def P (i : ℕ) : V 3 := (D : ℝ)⁻¹ • real (gradient i)
private def F (i : ℕ) : ℝ := value i / (D : ℝ)

private lemma comparisons (i j : Fin 5) :
    dot (P j.val) (X i.val - X j.val) + sq (P i.val - P j.val) / 2 ≤ F i.val - F j.val := by
  have h := (Int.cast_le (R := ℝ)).mpr (pairs i j)
  unfold lhs at h
  push_cast at h
  rw [real_prod, real_prod, real_sub, real_sub] at h
  simp only [X, P, F, ← smul_sub, sq, dm, md]
  norm_num [D] at h ⊢
  linarith only [h]

private lemma strides (i : Fin 3) : steps i = (stride i.val : ℝ) / 99 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by
    exact (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i
  rcases h with rfl | rfl | rfl <;> norm_num [steps, stride]

private lemma run {G : V 3 → V 3} (hG : ∀ i : Fin 5, G (X i.val) = P i.val) :
    Run 1 steps G X := by
  intro i
  have hp : G (X i.val) = P i.val := hG ⟨i.val, lt_trans i.isLt (by decide)⟩
  rw [hp, strides]
  funext k
  simp only [X, P, real, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, updates i k,
    Int.cast_sub, Int.cast_mul, div_one]
  norm_num [D]
  ring

private lemma radius : sq (X 0 - X 4) ≤ (1 : ℝ) ^ 2 := by
  have h : prod (position 0 - position 4) (position 0 - position 4) = (99 * D)^2 := by
    decide +kernel
  have h' := congrArg (fun a : ℤ => (a : ℝ)) h
  simp only [real_prod, real_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at h'
  simp only [X, ← smul_sub, sq, dm, md, h']
  norm_num [D]

private lemma origin : P 4 = 0 := by
  funext k
  simp [P, real, gradient]

private lemma last : Output (Last 3) X = X 3 := by
  funext k
  simp [Output, Last, Fin.sum_univ_four]

end Witness

open Witness in
/-- A function attaining the stated normalized gap exists in dimension three. -/
theorem feasible : 2 * demonstrated ∈ Gaps 1 1 steps (Last 3) := by
  obtain ⟨f, G, hM, hf, hG⟩ :=
    extend (fun i : Fin 5 => X i.val) (fun i => P i.val) (fun i => F i.val) comparisons
  have hs : SmoothConvex 1 f G := by simpa [Model, SmoothConvex] using hM
  refine ⟨3, by decide, f, G, X 4, X, hs, ?_, radius, run hG, ?_⟩
  · intro y
    have h0 : G (X 4) = 0 := (hG 4).trans origin
    simpa only [h0, dz, add_zero] using hs.1 (X 4) y
  · rw [last, show f (X 3) = F 3 from hf 3, show f (X 4) = F 4 from hf 4]
    norm_num [demonstrated, F, value, D]

end Average
