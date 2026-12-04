import OpenMathResearch.OrientedNegativeInterlace
import Mathlib.Tactic.Ring

open Polynomial Finset OpenMathResearch.OrientedNegativeInterlace
namespace Semiorder

/-- The two end deletions, full interval and interior, in that order. -/
def Gap (L R F M : ℝ[X]) (t : ℝ) : ℝ :=
  L.eval t * R.eval t - F.eval t * M.eval t

private theorem factorization {m : ℕ} {P : Polynomial ℝ} {r : Fin m → ℝ}
    (hr : CompleteNegativeRoots P r) :
    P = Polynomial.C P.leadingCoeff * ∏ i, (Polynomial.X - Polynomial.C (-r i)) := by
  classical
  have hinj : Function.Injective (fun i => -r i) := neg_injective.comp hr.2.1.injective
  have hc : P.roots.card = P.natDegree := by
    rw [hr.2.2.2, hr.1]
    change (Finset.univ.image (fun i => -r i)).card = m
    simpa using Finset.card_image_of_injective (s := Finset.univ) hinj
  have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc).symm
  rw [hr.2.2.2] at h
  refine h.trans (congrArg (fun q => Polynomial.C P.leadingCoeff * q) ?_)
  change (∏ x ∈ Finset.univ.image (fun i => -r i), (Polynomial.X - Polynomial.C x)) = _
  exact Finset.prod_image (fun _ _ _ _ h => hinj h)

private theorem eval_factorization {m : ℕ} {P : Polynomial ℝ} {r : Fin m → ℝ}
    (hr : CompleteNegativeRoots P r) (t : ℝ) :
    P.eval t = P.leadingCoeff * ∏ i, (t + r i) := by
  rw [factorization hr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_neg_eq_add]
  rw [← factorization hr]

theorem smaller_sign {m d : ℕ} {P : ℝ[X]} {r : Fin m → ℝ} {s : Fin d → ℝ}
    (hr : CompleteNegativeRoots P r) (lead : 0 < P.leadingCoeff)
    (hd : d = m ∨ d = m + 1) (ho : Oriented r s) (i : Fin d) :
    0 < (-1 : ℝ)^i.val * P.eval (-s i) := by
  classical
  have hc : (univ.filter (fun j : Fin m => j.val < i.val)).card = i.val := by
    let f : Fin i.val → Fin m := fun a => ⟨a.val, by omega⟩
    have hi : Function.Injective f := by
      intro a b hab
      exact Fin.ext (congrArg (fun y : Fin m => y.val) hab)
    have he : univ.filter (fun j : Fin m => j.val < i.val) = univ.image f := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨⟨j.val, h⟩, rfl⟩, fun ⟨a,ha⟩ => ha ▸ (show (f a).val < i.val from a.isLt)⟩
    rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  have hprod : (∏ j : Fin m, (if j.val < i.val then (-1 : ℝ) else 1)) = (-1 : ℝ)^i.val := by
    rw [← Finset.prod_filter, Finset.prod_const, hc]
  rw [eval_factorization hr, mul_left_comm, ← hprod, ← Finset.prod_mul_distrib]
  refine mul_pos lead (Finset.prod_pos fun j _ => ?_)
  split
  · next h =>
      let a : Fin m := ⟨i.val-1, by omega⟩
      have h₁ : r j ≤ r a := hr.2.1.monotone (Fin.le_def.mpr (by dsimp [a]; omega))
      have h₂ := ho.2 a i (by dsimp [a]; omega)
      linarith
  · next h =>
      let a : Fin m := ⟨i.val, by omega⟩
      have h₁ : r a ≤ r j := hr.2.1.monotone (Fin.le_def.mpr (by dsimp [a]; omega))
      have h₂ := ho.1 a i rfl
      linarith

/-- A positive endpoint determinant at the roots of one end deletion suffices. -/
theorem endpoint_step {m d e : ℕ} {M L R F : ℝ[X]}
    {r : Fin m → ℝ} {s : Fin d → ℝ}
    (hr : CompleteNegativeRoots M r) (hs : CompleteNegativeRoots L s)
    (hm : 0 < M.leadingCoeff) (hd : d = m ∨ d = m+1) (ho : Oriented r s)
    (hf : F.natDegree = e) (he : e = d ∨ e = d+1)
    (hz : 0 < F.eval 0) (hl : 0 < F.leadingCoeff)
    (gap : ∀ i, 0 < Gap L R F M (-s i)) :
    ∃ u : Fin e → ℝ, CompleteNegativeRoots F u ∧ Oriented s u := by
  classical
  apply next_of_signs_at_all_old_roots hs hf he hz hl
  intro i
  have hmem : -s i ∈ L.roots := by
    rw [hs.2.2.2]
    change -s i ∈ Finset.univ.image (fun j => -s j)
    exact Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hzero : L.eval (-s i) = 0 := (mem_roots'.mp hmem).2
  have g := gap i
  rw [Gap, hzero, zero_mul, zero_sub] at g
  have a := smaller_sign hr hm hd ho i
  have b := mul_pos (mul_pos a a) g
  rw [pow_succ]
  have eqn : ((-1 : ℝ)^i.val * M.eval (-s i)) * ((-1 : ℝ)^i.val * M.eval (-s i)) *
      -(F.eval (-s i) * M.eval (-s i)) =
      ((-1 : ℝ)^i.val * -1 * F.eval (-s i)) * ((-1 : ℝ)^i.val * M.eval (-s i)) *
      (M.eval (-s i))^2 := by ring
  rw [eqn] at b
  exact pos_of_mul_pos_left (pos_of_mul_pos_left b (sq_nonneg _)) a.le

#print axioms endpoint_step

/-- Orientation together with complete root lists, including the constant case. -/
def Link (a b : ℝ[X]) : Prop :=
  ∃ (r : Fin a.natDegree → ℝ) (s : Fin b.natDegree → ℝ),
    CompleteNegativeRoots a r ∧ CompleteNegativeRoots b s ∧ Oriented r s

def StepDegree (a b : ℝ[X]) : Prop :=
  b.natDegree = a.natDegree ∨ b.natDegree = a.natDegree + 1

theorem lift_link {L R F M : ℝ[X]} (link : Link M L)
    (d₁ : StepDegree M L) (d₂ : StepDegree L F)
    (hm : 0 < M.leadingCoeff) (hz : 0 < F.eval 0) (hl : 0 < F.leadingCoeff)
    (gap : ∀ x : ℝ, x < 0 → 0 < Gap L R F M x) : Link L F := by
  obtain ⟨r,s,hr,hs,ho⟩ := link
  obtain ⟨u,hu,huo⟩ := endpoint_step hr hs hm d₁ ho rfl d₂ hz hl
    (fun i => gap _ (neg_neg_of_pos (hs.2.2.1 i)))
  exact ⟨s,u,hs,hu,huo⟩

/-- Row i, length n. No root hypotheses beyond length one. -/
theorem interval_induction (W : ℕ → ℕ → ℝ[X])
    (base : ∀ i, Link (W i 0) (W i 1) ∧ Link (W (i+1) 0) (W i 1))
    (degree : ∀ i n, StepDegree (W i n) (W i (n+1)) ∧
        StepDegree (W (i+1) n) (W i (n+1)))
    (lead : ∀ i n, 0 < (W i n).leadingCoeff)
    (zero : ∀ i n, 0 < (W i n).eval 0)
    (gap : ∀ i n (x : ℝ), x < 0 →
        0 < Gap (W i (n+1)) (W (i+1) (n+1)) (W i (n+2)) (W (i+1) n) x)
    (n i : ℕ) : Link (W i n) (W i (n+1)) ∧ Link (W (i+1) n) (W i (n+1)) := by
  induction n generalizing i with
  | zero => exact base i
  | succ n ih =>
    constructor
    · exact lift_link (ih i).2 (degree i n).2 (degree i (n+1)).1
        (lead _ _) (zero _ _) (lead _ _) (gap i n)
    · apply lift_link (R := W i (n+1)) (ih (i+1)).1 (degree (i+1) n).1
        (degree i (n+1)).2 (lead _ _) (zero _ _) (lead _ _)
      intro x hx
      simpa only [Gap, mul_comm] using gap i n x hx

#print axioms interval_induction
end Semiorder
