import JointNull

noncomputable section
namespace CellAverage
open Finset

variable {n : ℕ} {q b : Poly} {x y : ℕ → ℝ}

/-- A diagonal evaluation block of order n(n+1) has the largest
possible rank. The two halves must each have full column rank. -/
theorem lower_rank (hn : 0 < n) {f : ℝ → ℝ → Poly}
    (joint : Joint (2*n-1) f) (degree : ∀ s r, Degree (2*n) (f s r))
    (diag : ∀ i < n*(n+1), val (f (x i) (y i)) (x i) (y i) ≠ 0)
    (off : ∀ i < n*(n+1), ∀ j < n*(n+1), i ≠ j → val (f (x i) (y i)) (x j) (y j) = 0)
    (c : Index → ℝ)
    (dep : ∀ i < n*(n+1), ∑ z ∈ basis (n-1), c z * (x i ^ z.1 * y i ^ z.2) = 0)
    (z : Index) (hz : z ∈ basis (n-1)) : c z = 0 := by
  classical
  by_contra hne
  let s := basis (n-1)
  let t := range (n*(n+1))
  let points i (j : Index) := x i ^ j.1 * y i ^ j.2
  let mat (i : ℕ) : Index ⊕ Index → ℝ :=
    Sum.elim (points i) (fun j => coeff (f (x i) (y i)) j.1 j.2)
  have lt : ((s.erase z).disjSum s).card < t.card := by
    have e : 2*s.card = n*(n+1) := by
      unfold s
      rw [card_basis,show n-1+1 = n by omega,show n-1+2 = n+1 by omega]
    rw [card_disjSum,card_erase_of_mem (show z ∈ s from hz)]
    have := card_pos.mpr (show s.Nonempty from ⟨_,hz⟩)
    unfold t
    rw [card_range]
    omega
  obtain ⟨u,⟨i,hi,ne⟩,h⟩ := null_vector t _ mat lt
  have ex j (hj : j ∈ s) (hjz : j ≠ z) : ∑ i ∈ t, u i * points i j = 0 :=
    h (.inl j) (mem_disjSum.mpr (.inl ⟨j,mem_erase.mpr ⟨hjz,hj⟩,rfl⟩))
  have ha j (hj : j ∈ s) : ∑ i ∈ t, u i * points i j = 0 := by
    by_cases e : j = z
    · subst j
      have sum : ∑ v ∈ s, c v * (∑ i ∈ t, u i * points i v) = 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        apply sum_eq_zero
        intro l hl
        simp only [mul_left_comm (c _) (u l),← mul_sum]
        exact mul_eq_zero_of_right _ (dep l (mem_range.mp hl))
      rw [sum_eq_single_of_mem z hj] at sum
      · exact (mul_eq_zero.mp sum).resolve_left hne
      · intro w hw hwz
        rw [ex w hw hwz, mul_zero]
    exact ex j hj e
  have hb j (hj : j ∈ s) : ∑ i ∈ t, u i * coeff (f (x i) (y i)) j.1 j.2 = 0 :=
    h (.inr j) (mem_disjSum.mpr (.inr ⟨j,hj,rfl⟩))
  have ev : ∑ j ∈ t, u j * val (f (x j) (y j)) (x i) (y i) = 0 :=
    joint.vanish_all hn degree ha hb _
  rw [sum_eq_single_of_mem i hi] at ev
  · exact mul_ne_zero ne (diag i (mem_range.mp hi)) ev
  · intro j hj hji
    rw [off j (mem_range.mp hj) i (mem_range.mp hi) hji,mul_zero]

end CellAverage
