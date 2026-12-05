import Endpoint
import Mathlib.Tactic.Ring

open Polynomial OpenMathResearch.OrientedNegativeInterlace

namespace Ladder

/-- Opposite signs at consecutive finite test points isolate every next root
strictly within the bound. -/
private theorem bounded_step {m : ℕ} {P : ℝ[X]} {s : Fin m → ℝ} {b : ℝ}
    (hdegree : P.natDegree = m + 1) (hne : P ≠ 0)
    (hmono : StrictMono s) (hpos : ∀ i, 0 < s i) (hb : 0 < b)
    (hbound : ∀ i, s i < b) (hz : 0 < P.eval 0)
    (hend : 0 < (-1 : ℝ)^(m+1) * P.eval (-b))
    (hsign : ∀ i, 0 < (-1 : ℝ)^(i.val + 1) * P.eval (-s i)) :
    ∃ r : Fin (m+1) → ℝ, CompleteNegativeRoots P r ∧ Oriented s r ∧
      ∀ i, r i < b := by
  let l (i : Fin (m+1)) := if h : 0 < i.val then s ⟨i.val - 1, by omega⟩ else 0
  let u (i : Fin (m+1)) := if h : i.val < m then s ⟨i.val, h⟩ else b
  have hnonneg (i : Fin (m+1)) : 0 ≤ l i := by
    dsimp [l]
    split
    · exact (hpos _).le
    · exact le_rfl
  have hwidth (i : Fin (m+1)) : l i < u i := by
    dsimp [l, u]
    split <;> split
    · apply hmono
      change i.val - 1 < i.val
      omega
    · exact hbound _
    · exact hpos _
    · exact hb
  have horder (i : Fin ((m+1) - 1)) :
      u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤
        l ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
    have hi : i.val < m := i.isLt
    have hp : 0 < i.val + 1 := Nat.zero_lt_succ _
    unfold u l
    rw [dif_pos hi, dif_pos hp]
    exact le_of_eq (congrArg s (Fin.ext (by simp)))
  have hleft (i : Fin (m+1)) : 0 < (-1 : ℝ)^i.val * P.eval (-l i) := by
    dsimp [l]
    split
    · next hi =>
      have h := hsign ⟨i.val - 1, by omega⟩
      change 0 < (-1 : ℝ)^(i.val - 1 + 1) * P.eval (-s ⟨i.val - 1, by omega⟩) at h
      rwa [show i.val - 1 + 1 = i.val by omega] at h
    · next hi =>
      have hv : i.val = 0 := by omega
      simpa [hv] using hz
  have hright (i : Fin (m+1)) : 0 < (-1 : ℝ)^(i.val + 1) * P.eval (-u i) := by
    dsimp [u]
    split
    · next hi => exact hsign ⟨i.val, hi⟩
    · next hi =>
      have hv : i.val = m := by omega
      simpa only [hv] using hend
  have hopposite (i : Fin (m+1)) : P.eval (-l i) * P.eval (-u i) < 0 := by
    have h := mul_pos (hleft i) (hright i)
    rw [pow_succ (-1 : ℝ) i.val] at h
    have hprod : ((-1 : ℝ)^i.val * P.eval (-l i)) *
        ((-1 : ℝ)^i.val * -1 * P.eval (-u i)) =
        -(((-1 : ℝ)^i.val)^2 * (P.eval (-l i) * P.eval (-u i))) := by ring
    rw [hprod] at h
    have hp : 0 < ((-1 : ℝ)^i.val)^2 := by
      rw [pow_two]
      exact mul_self_pos.mpr (pow_ne_zero _ (by norm_num))
    exact ((mul_neg_iff.mp (neg_pos.mp h)).resolve_right (fun hh => hp.not_gt hh.1)).2
  obtain ⟨r, hr, hbox⟩ :=
    roots_of_disjoint_intervals l u hdegree hne hnonneg hwidth horder hopposite
  refine ⟨r, hr, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have hj : j.val < m := by omega
    simpa [u, hj, hij] using (hbox j).2
  · intro i j hij
    have hj : 0 < j.val := by omega
    have hl : l j = s i := by
      unfold l
      rw [dif_pos hj]
      apply congrArg s
      apply Fin.ext
      change j.val - 1 = i.val
      omega
    rw [← hl]
    exact (hbox j).1
  · intro i
    have hi : u i ≤ b := by
      dsimp [u]
      split
      · exact (hbound _).le
      · exact le_rfl
    exact (hbox i).2.trans_le hi

/-- Positive adjacent determinants inside the moving bound give complete
negative root lists and strict consecutive interlacing. -/
theorem root_induction (W : ℕ → ℝ[X]) (B : ℕ → ℝ)
    (degree : ∀ n, (W n).natDegree = n)
    (lead : ∀ n, 0 < (W n).leadingCoeff)
    (zero : ∀ n, 0 < (W n).eval 0)
    (bpos : ∀ n, 0 < B n) (bmono : Monotone B)
    (boundary : ∀ n, 0 < (-1 : ℝ)^n * (W n).eval (-(B n)))
    (gap : ∀ n (x : ℝ), 0 < x → x ≤ B (n+1) →
      0 < ((W (n+1)).eval (-x))^2 - (W n).eval (-x)*(W (n+2)).eval (-x)) :
    ∀ n, ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
      CompleteNegativeRoots (W n) r ∧ CompleteNegativeRoots (W (n+1)) s ∧ Oriented r s := by
  classical
  have hne (n : ℕ) : W n ≠ 0 := leadingCoeff_ne_zero.mp (lead n).ne'
  have bounded (n : ℕ) : ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
      CompleteNegativeRoots (W n) r ∧ CompleteNegativeRoots (W (n+1)) s ∧
      Oriented r s ∧ (∀ i, s i < B (n+1)) := by
    induction n with
    | zero =>
      let empty : Fin 0 → ℝ := Fin.elim0
      obtain ⟨r, hr, _⟩ := roots_of_disjoint_intervals empty empty
        (degree 0) (hne 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      obtain ⟨s, hs, ho, hb⟩ :=
        bounded_step (s := r) (degree 1) (hne 1) hr.2.1 hr.2.2.1 (bpos 1)
          (fun i => Fin.elim0 i) (zero 1) (boundary 1) (fun i => Fin.elim0 i)
      exact ⟨r, s, hr, hs, ho, hb⟩
    | succ n ih =>
      obtain ⟨r, s, hr, hs, ho, hb⟩ := ih
      have hsign (i : Fin (n+1)) :
          0 < (-1 : ℝ)^(i.val + 1) * (W (n+2)).eval (-s i) := by
        have hmem : -s i ∈ (W (n+1)).roots := by
          rw [hs.2.2.2]
          change -s i ∈ Finset.univ.image (fun j => -s j)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hzero : (W (n+1)).eval (-s i) = 0 := (mem_roots'.mp hmem).2
        have g := gap n (s i) (hs.2.2.1 i) (hb i).le
        rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] at g
        have a := Semiorder.smaller_sign hr (lead n) (Or.inr rfl) ho i
        have h := mul_pos (mul_pos a a) g
        rw [pow_succ]
        have eqn : ((-1 : ℝ)^i.val * (W n).eval (-s i)) *
            ((-1 : ℝ)^i.val * (W n).eval (-s i)) *
            -((W n).eval (-s i) * (W (n+2)).eval (-s i)) =
            ((-1 : ℝ)^i.val * -1 * (W (n+2)).eval (-s i)) *
            ((-1 : ℝ)^i.val * (W n).eval (-s i)) * ((W n).eval (-s i))^2 := by ring
        rw [eqn] at h
        exact pos_of_mul_pos_left (pos_of_mul_pos_left h (sq_nonneg _)) a.le
      obtain ⟨u, hu, hou, hub⟩ :=
        bounded_step (degree (n+2)) (hne (n+2)) hs.2.1 hs.2.2.1 (bpos (n+2))
          (fun i => (hb i).trans_le (bmono (by omega))) (zero (n+2)) (boundary (n+2)) hsign
      exact ⟨s, u, hs, hu, hou, hub⟩
  intro n
  obtain ⟨r, s, hr, hs, ho, _⟩ := bounded n
  exact ⟨r, s, hr, hs, ho⟩

#print axioms root_induction

end Ladder
