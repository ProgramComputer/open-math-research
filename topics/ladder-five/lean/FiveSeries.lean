import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix
open Polynomial

namespace Five

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

noncomputable section

private abbrev Pair := {p : Fin 21 × Fin 21 // p.1 < p.2}

private theorem pair_card : Fintype.card Pair = 210 := by decide +kernel

/-- Each strictly ordered pair contributes its two off-diagonal terms. -/
private theorem sum_pairs (g : Fin 21 × Fin 21 → ℝ)
    (hg : ∀ i, g (i, i) = 0) :
    ∑ p, g p = ∑ p : Pair, (g p + g (p.val.2, p.val.1)) := by
  classical
  let lo := (Finset.univ : Finset (Fin 21 × Fin 21)).filter fun p => p.1 < p.2
  let hi := (Finset.univ : Finset (Fin 21 × Fin 21)).filter fun p => p.2 < p.1
  have hhi : hi.sum g = lo.sum (fun p => g (p.2, p.1)) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p h
      simpa [lo, hi] using h
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p h
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simpa [lo, hi] using h
    · intro p _
      simp
  have hlo : (lo ∪ hi).sum g = ∑ p, g p := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    have h : p.1 = p.2 := by
      simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_lt] at hp
      exact le_antisymm hp.2 hp.1
    obtain ⟨a, b⟩ := p
    dsimp at h
    subst b
    exact hg a
  rw [← hlo, Finset.sum_union, hhi, ← Finset.sum_add_distrib]
  · exact Finset.sum_subtype (p := fun p : Fin 21 × Fin 21 => p.1 < p.2) lo
      (fun _ => by simp [lo]) (fun p => g p + g (p.2, p.1))
  · refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hp' : p.1 < p.2 := by simpa [lo] using hp
    have hq' : p.2 < p.1 := by simpa [hi] using hq
    exact (lt_asymm hp' hq')

private def minors (u v : Fin 21 → ℝ) (p : Pair) : ℝ :=
  u p.val.1 * v p.val.2 - v p.val.1 * u p.val.2

private def exterior (A : Matrix (Fin 21) (Fin 21) ℝ) : Matrix Pair Pair ℝ :=
  fun p q => A p.val.1 q.val.1 * A p.val.2 q.val.2 -
    A p.val.1 q.val.2 * A p.val.2 q.val.1

private theorem exterior_mulVec (A : Matrix (Fin 21) (Fin 21) ℝ) (u v : Fin 21 → ℝ) :
    minors (A *ᵥ u) (A *ᵥ v) = exterior A *ᵥ minors u v := by
  funext p
  let g : Fin 21 × Fin 21 → ℝ := fun q =>
    A p.val.1 q.2 * A p.val.2 q.1 * (u q.2 * v q.1 - v q.2 * u q.1)
  calc
    _ = ∑ q, g q := by
      simp only [minors, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [g]
      ring
    _ = ∑ q : Pair, (g q + g (q.val.2, q.val.1)) :=
      sum_pairs g (fun i => by dsimp [g]; ring)
    _ = _ := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [g, exterior, minors]
      ring

private def companion (a : Fin 21 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ :=
  fun i j => if i.val + 1 < 21 then (if j.val = i.val + 1 then 1 else 0) else a j.rev

private def window (f : ℕ → ℝ) (n : ℕ) : Fin 21 → ℝ :=
  fun i => f (n + i.val)

private theorem window_step (f : ℕ → ℝ) (c : Fin 21 → ℝ)
    (hf : ∀ n, f (n+21) = ∑ i : Fin 21, c i * f (n+(20-i.val))) (n : ℕ) :
    window f (n+1) = companion c *ᵥ window f n := by
  funext i
  simp only [window, companion, Matrix.mulVec, dotProduct]
  split_ifs with hi
  · let j : Fin 21 := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single j]
    · simp [j, Nat.add_assoc, Nat.add_comm 1 i.val]
    · intro b _ hb
      have hn : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
      simp [hn]
    · simp
  · have hi' : i.val = 20 := by omega
    rw [hi', show n+1+20 = n+21 by omega, hf]
    calc
      _ = ∑ j : Fin 21, c j.rev * f (n + (20 - j.rev.val)) :=
        (Equiv.sum_comp Fin.revPerm _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        congr 2
        simp only [Fin.val_rev]
        omega

private theorem left_mulVec_sum {ι : Type*} [Fintype ι]
    (B : Matrix Pair Pair ℝ) (t : ι → Pair → ℝ) :
    B *ᵥ (∑ i, t i) = ∑ i, B *ᵥ t i := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]


private theorem orbit_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (v : ℕ → ι → ℝ)
    (hv : ∀ n, v (n+1) = B *ᵥ v n) (n j : ℕ) :
    v (n+j) = (B^j) *ᵥ v n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ, hv, ih, Matrix.mulVec_mulVec, pow_succ']

/-- The dimension bounds the number of consecutive zero observations needed. -/
private theorem orbit_zero (B : Matrix Pair Pair ℝ) (v : ℕ → Pair → ℝ)
    (hv : ∀ n, v (n+1) = B *ᵥ v n)
    (p : Pair) (h : ∀ n < 210, v n p = 0) : ∀ n, v n p = 0 := by
  have hd : B.charpoly.natDegree = 210 := Matrix.charpoly_natDegree_eq_dim B |>.trans pair_card
  have hc : B.charpoly.coeff 210 = 1 := hd ▸ B.charpoly_monic.coeff_natDegree
  have hCH := B.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_smul] at hCH
  intro n
  induction n using Nat.strong_induction_on
  · rename_i n ih
    by_cases hn : n < 210
    · exact h n hn
    let m := n - 210
    have he : m + 210 = n := by dsimp [m]; omega
    have hh := congrArg (fun M : Matrix Pair Pair ℝ => (M *ᵥ v m) p) hCH
    simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
      Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← orbit_formula B v hv] at hh
    rw [he] at hh
    rw [Finset.sum_eq_zero (fun j hj => ?_), zero_add] at hh
    · exact hh
    · have hj' : j < 210 := Finset.mem_range.mp hj
      rw [ih (m+j) (by omega), mul_zero]

/-- A candidate determinant recurrence is forced by 210 initial residuals. -/
theorem determinant_recurrence (f : ℕ → ℝ) (c : Fin 21 → ℝ)
    (hf : ∀ n, f (n+21) = ∑ i : Fin 21, c i * f (n+(20-i.val)))
    (a : Fin 210 → ℝ) (k : ℕ)
    (h : ∀ n < 210,
      f (n+210*k+1)^2 - f (n+210*k)*f (n+210*k+2) =
        ∑ i : Fin 210, a i * (f (n+(209-i.val)*k+1)^2 -
          f (n+(209-i.val)*k)*f (n+(209-i.val)*k+2))) :
    ∀ n,
      f (n+210*k+1)^2 - f (n+210*k)*f (n+210*k+2) =
        ∑ i : Fin 210, a i * (f (n+(209-i.val)*k+1)^2 -
          f (n+(209-i.val)*k)*f (n+(209-i.val)*k+2)) := by
  let B := exterior (companion c)
  let w : ℕ → Pair → ℝ := fun n => minors (window f (n+1)) (window f n)
  have hw (n : ℕ) : w (n+1) = B *ᵥ w n := by
    dsimp only [w, B]
    rw [window_step f c hf (n+1), window_step f c hf n, exterior_mulVec]
  let v : ℕ → Pair → ℝ := fun n =>
    w (n+210*k) - ∑ i : Fin 210, a i • w (n+(209-i.val)*k)
  have hv (n : ℕ) : v (n+1) = B *ᵥ v n := by
    simp only [v, Matrix.mulVec_sub, left_mulVec_sum, Matrix.mulVec_smul]
    have step (j : ℕ) : w (n+1+j) = B *ᵥ w (n+j) := by
      rw [show n+1+j = n+j+1 by omega, hw]
    simp only [step]
  let p : Pair := ⟨(0, 1), by decide⟩
  have hp (n : ℕ) : w n p = f (n+1)^2 - f n * f (n+2) := by
    change f (n+1) * f ((n+1)) - f n * f (n+1+1) = _
    rw [pow_two]
  have hbase (n : ℕ) : v n p = 0 ↔
      f (n+210*k+1)^2 - f (n+210*k)*f (n+210*k+2) =
        ∑ i : Fin 210, a i * (f (n+(209-i.val)*k+1)^2 -
          f (n+(209-i.val)*k)*f (n+(209-i.val)*k+2)) := by
    simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp,
      sub_eq_zero]
  exact fun n => (hbase n).mp (orbit_zero B v hv p (fun j hj => (hbase j).mpr (h j hj)) n)

end
end Five
