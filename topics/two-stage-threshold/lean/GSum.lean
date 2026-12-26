import GMoment

/-!
# Strict positivity after two applications of U

The grid formula is strictly positive on nonzero squares within its
degree range. Hence the support has more than d/2 points. At even d,
two translates of the support give at least d+1 distinct sums. A nonzero
polynomial of degree at most d cannot vanish at all of them.
-/

noncomputable section
open Polynomial

namespace Threshold
namespace GridSums

variable {r : ℝ} {k d : ℕ} {w : Fin k → ℝ} {F : ℝ[X]}

private lemma integrate
    (hm : ∀ f : ℝ[X], f.natDegree ≤ d →
      (∑ i, w i * (T r f).eval (i.val : ℝ)) = f.eval 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    moment0 r p = ∑ i, w i * p.eval (i.val : ℝ) := by
  simpa only [moment0, T_U] using (hm (U r p) ((U_deg r p).le.trans hp)).symm

private def nodes (w : Fin k → ℝ) : Finset ℕ :=
  (Finset.univ.filter (fun i => 0 < w i)).image Fin.val

private lemma mem_nodes {n : ℕ} : n ∈ nodes w ↔ ∃ i : Fin k, 0 < w i ∧ i.val = n := by
  simp [nodes]

private lemma nodes_nonempty (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1) :
    (nodes w).Nonempty := by
  by_contra h
  have hz (i : Fin k) : w i = 0 := by
    rcases (hw i).eq_or_lt with he | hp
    · exact he.symm
    exact (h ⟨i.val, mem_nodes.mpr ⟨i, hp, rfl⟩⟩).elim
  simp [hz] at hs

/-- Form the product of one linear factor for each point. -/
private lemma vanishing_poly (A : Finset ℕ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree = A.card ∧ ∀ i ∈ A, p.eval (i : ℝ) = 0 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | @insert n A hn ih =>
    obtain ⟨p, hp, hd, hz⟩ := ih
    refine ⟨(X - C (n : ℝ)) * p, mul_ne_zero (X_sub_C_ne_zero _) hp, ?_, ?_⟩
    · rw [natDegree_mul (X_sub_C_ne_zero _) hp, natDegree_X_sub_C, hd,
        Finset.card_insert_of_notMem hn, add_comm]
    intro i hi
    rw [eval_mul, eval_sub, eval_X, eval_C]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [sub_self, zero_mul]
    rw [hz _ hi, mul_zero]

/-- Squaring the vanishing polynomial would contradict the half-line
sign rule if the formula were supported on too few points. -/
private lemma many_nodes (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ f : ℝ[X], f.natDegree ≤ d →
      (∑ i, w i * (T r f).eval (i.val : ℝ)) = f.eval 0) :
    d < 2 * (nodes w).card := by
  by_contra! hd
  obtain ⟨p, hp, hdeg, hz⟩ := vanishing_poly (nodes w)
  have hd2 : (p ^ 2).natDegree ≤ d := by rw [natDegree_pow, hdeg]; exact hd
  have hn : U r (p ^ 2) ≠ 0 := by
    intro he
    apply pow_ne_zero 2 hp
    rw [← T_U r (p ^ 2), he]
    simp [T]
  have hpos : 0 < moment0 r (p ^ 2) := by
    apply grid_half hr _ hn
    intro x _
    rw [T_U, eval_pow]
    exact sq_nonneg _
  rw [integrate hm _ hd2] at hpos
  apply hpos.ne'
  apply Finset.sum_eq_zero
  intro i _
  rcases (hw i).eq_or_lt with he | hi
  · rw [← he, zero_mul]
  rw [eval_pow, hz i.val (mem_nodes.mpr ⟨i, hi, rfl⟩)]
  simp

/-- Removing one linear factor leaves all the other distinct roots. -/
private lemma root_count (A : Finset ℕ) (hn : F ≠ 0)
    (hz : ∀ i ∈ A, F.eval (i : ℝ) = 0) : A.card ≤ F.natDegree := by
  induction A using Finset.induction_on generalizing F with
  | empty => simp
  | @insert n A hnA ih =>
    obtain ⟨p, rfl⟩ := dvd_iff_isRoot.mpr
      (show F.IsRoot (n : ℝ) from hz n (Finset.mem_insert_self _ _))
    have hp : p ≠ 0 := fun he => hn (by rw [he, mul_zero])
    have hrest (i : ℕ) (hi : i ∈ A) : p.eval (i : ℝ) = 0 := by
      have h := hz i (Finset.mem_insert_of_mem hi)
      rw [eval_mul, eval_sub, eval_X, eval_C] at h
      have hne : (i : ℝ) ≠ n := by
        intro he
        exact hnA ((Nat.cast_injective he : i = n) ▸ hi)
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    rw [Finset.card_insert_of_notMem hnA, natDegree_mul (X_sub_C_ne_zero _) hp,
      natDegree_X_sub_C, add_comm 1]
    exact Nat.succ_le_succ (ih hp hrest)

/-- Translating A by its least and greatest points gives disjoint copies
after removing the greatest element from the first copy. -/
private lemma nonzero_pair (A : Finset ℕ) (ha : A.Nonempty)
    (hd : Even d) (hc : d < 2 * A.card) (hn : F ≠ 0) (hf : F.natDegree ≤ d) :
    ∃ i ∈ A, ∃ j ∈ A, F.eval ((i + j : ℕ) : ℝ) ≠ 0 := by
  let a := A.min' ha
  let b := A.max' ha
  have hamin : a ∈ A := A.min'_mem ha
  have hbmax : b ∈ A := A.max'_mem ha
  let L := (A.erase b).image (fun i => a + i)
  let R := A.image (fun j => b + j)
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro n hnL hnR
    obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp hnL
    obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp hnR
    obtain ⟨hib, hiA⟩ := Finset.mem_erase.mp hi
    have h₁ : i < b := lt_of_le_of_ne (A.le_max' i hiA) hib
    have h₂ : a ≤ j := A.min'_le j hj
    change a + i = n at hei
    change b + j = n at hej
    omega
  have hcard : (L ∪ R).card = (A.card - 1) + A.card := by
    rw [Finset.card_union_of_disjoint hdis]
    unfold L R
    rw [Finset.card_image_of_injective _ (add_right_injective a),
      Finset.card_image_of_injective _ (add_right_injective b), Finset.card_erase_of_mem hbmax]
  by_contra! hz
  have hall (n : ℕ) (hn : n ∈ L ∪ R) : F.eval (n : ℝ) = 0 := by
    rcases Finset.mem_union.mp hn with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact hz a hamin i (Finset.mem_erase.mp hi).2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact hz b hbmax j hj
  have hle := (root_count _ hn hall).trans hf
  obtain ⟨m, hm⟩ := hd
  omega

end GridSums

/-- A nonzero grid-nonnegative polynomial through even degree d has
strictly positive double moment under a formula exact through degree d. -/
theorem double_pos {r : ℝ} {k d : ℕ} (hr : 0 < r) (hd : Even d)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hm : ∀ f : ℝ[X], f.natDegree ≤ d →
      (∑ i, w i * (T r f).eval (i.val : ℝ)) = f.eval 0)
    {F : ℝ[X]} (hn : F ≠ 0) (hf : F.natDegree ≤ d) (hg : Grid F) :
    0 < (U r (U r F)).eval 0 := by
  obtain ⟨a, ha, b, hb, hpair⟩ := GridSums.nonzero_pair _ (GridSums.nodes_nonempty hw hs)
    hd (GridSums.many_nodes hr hw hm) hn hf
  obtain ⟨i, hi, rfl⟩ := GridSums.mem_nodes.mp ha
  obtain ⟨j, hj, rfl⟩ := GridSums.mem_nodes.mp hb
  have hshift (n : ℕ) :
      (U r F).eval (n : ℝ) = ∑ t, w t * F.eval ((t.val + n : ℕ) : ℝ) := by
    rw [← moment_translate]
    simpa only [eval_comp, eval_add, eval_X, eval_C, Nat.cast_add] using
      GridSums.integrate hm _ ((shift_degree (n : ℝ) F).trans hf)
  have hnonneg (n : ℕ) : 0 ≤ (U r F).eval (n : ℝ) := by
    rw [hshift]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (hg _)
  change 0 < moment0 r (U r F)
  rw [GridSums.integrate hm _ ((U_deg r F).le.trans hf)]
  refine Finset.sum_pos' (fun t _ => mul_nonneg (hw t) (hnonneg _))
    ⟨j, Finset.mem_univ j, mul_pos hj ?_⟩
  rw [hshift]
  exact Finset.sum_pos' (fun t _ => mul_nonneg (hw t) (hg _))
    ⟨i, Finset.mem_univ i, mul_pos hi (lt_of_le_of_ne (hg _) hpair.symm)⟩

end Threshold
