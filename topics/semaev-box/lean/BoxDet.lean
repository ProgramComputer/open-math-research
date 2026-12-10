import BoxDefinitions

namespace BoxShift
open MvPolynomial
variable {m : ℕ} {R : Type*} [CommRing R]

private lemma exists_mul_exponents {f g : MvPolynomial (Fin m) R} {a : Fin m →₀ ℕ}
    (ha : a ∈ (f * g).support) : ∃ b ∈ f.support, ∃ c ∈ g.support, b + c = a := by
  have h := mem_support_iff.mp ha
  rw [coeff_mul] at h
  obtain ⟨r, hr, hrc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hb : coeff r.1 f ≠ 0 := by
    intro hz
    simp [hz] at hrc
  have hc : coeff r.2 g ≠ 0 := by
    intro hz
    simp [hz] at hrc
  exact ⟨r.1, mem_support_iff.mpr hb, r.2, mem_support_iff.mpr hc,
    Finset.mem_antidiagonal.mp hr⟩

private lemma support_one_exp {a : Fin m →₀ ℕ}
    (ha : a ∈ (1 : MvPolynomial (Fin m) R).support) : a = 0 := by
  classical
  have h := mem_support_iff.mp ha
  by_contra hn
  exact h (by simp [coeff_one, Ne.symm hn])

/-- Every exponent of a power is bounded by the power times the per-coordinate bound. -/
lemma support_pow_bounds {D : ℕ} {f : MvPolynomial (Fin m) R}
    (hf : ∀ a ∈ f.support, ∀ i, a i ≤ D) {e : ℕ} {a : Fin m →₀ ℕ}
    (ha : a ∈ (f ^ e).support) (i : Fin m) : a i ≤ D * e := by
  induction e generalizing a with
  | zero =>
    rw [pow_zero] at ha
    simp [support_one_exp ha]
  | succ e ih =>
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := exists_mul_exponents ha
    simpa only [Finsupp.add_apply, Nat.mul_succ] using Nat.add_le_add (ih hb) (hf c hc i)

/-- Every exponent of a shift lies in its full translated budget box. -/
lemma support_shift_bounds {D : ℕ} {f : MvPolynomial (Fin m) R}
    (hf : ∀ a ∈ f.support, ∀ i, a i ≤ D) {u : Exp m} {e : ℕ} {a : Fin m →₀ ℕ}
    (ha : a ∈ (shift f u e).support) (i : Fin m) : u i ≤ a i ∧ a i ≤ u i + D * e := by
  unfold shift at ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_mul_exponents ha
  have hb' : b = expMon u := by
    classical
    have h := mem_support_iff.mp hb
    by_contra hn
    exact h (by simp [coeff_monomial, Ne.symm hn])
  subst b
  simp only [Finsupp.add_apply, expMon_apply]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (support_pow_bounds hf hc i) _⟩

private lemma TopBox.one (m : ℕ) : TopBox 0 (1 : MvPolynomial (Fin m) R) := by
  refine ⟨fun a ha i => ?_, ?_⟩
  · simp [support_one_exp ha]
  · have h : expMon (fun _ : Fin m => 0) = 0 := by ext i; simp
    rw [h, coeff_one, if_pos rfl]

private lemma TopBox.mul {D E : ℕ} {f g : MvPolynomial (Fin m) R}
    (hf : TopBox D f) (hg : TopBox E g) : TopBox (D + E) (f * g) := by
  refine ⟨?_, ?_⟩
  · intro a ha i
    obtain ⟨b, hb, c, hc, rfl⟩ := exists_mul_exponents ha
    exact Nat.add_le_add (hf.1 b hb i) (hg.1 c hc i)
  · let b : Fin m →₀ ℕ := expMon (fun _ => D)
    let c : Fin m →₀ ℕ := expMon (fun _ => E)
    have hbc : b + c = expMon (fun _ => D + E) := by ext i; simp [b, c]
    rw [coeff_mul, Finset.sum_eq_single (b, c)]
    · exact show coeff b f * coeff c g = 1 by rw [hf.2, hg.2, mul_one]
    · intro a ha hne
      by_contra h
      have hb : a.1 ∈ f.support := mem_support_iff.mpr (by
        intro hz
        simp [hz] at h)
      have hc : a.2 ∈ g.support := mem_support_iff.mpr (by
        intro hz
        simp [hz] at h)
      have hab := Finset.mem_antidiagonal.mp ha
      have hcoord (i : Fin m) : a.1 i = D ∧ a.2 i = E := by
        have hv := DFunLike.congr_fun hab i
        simp only [Finsupp.add_apply, expMon_apply] at hv
        have h₁ := hf.1 _ hb i
        have h₂ := hg.1 _ hc i
        omega
      apply hne
      apply Prod.ext
      · ext i
        exact (hcoord i).1.trans (expMon_apply (fun _ : Fin m => D) i).symm
      · ext i
        exact (hcoord i).2.trans (expMon_apply (fun _ : Fin m => E) i).symm
    · intro hn
      exact (hn (Finset.mem_antidiagonal.mpr hbc)).elim

lemma TopBox.pow {D : ℕ} {f : MvPolynomial (Fin m) R} (hf : TopBox D f) (e : ℕ) :
    TopBox (D * e) (f ^ e) := by
  induction e with
  | zero => simpa using (TopBox.one (R := R) m)
  | succ e ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul hf

/-- The coefficient at the upper corner of a shift is one. -/
lemma coeff_shift_top {D : ℕ} {f : MvPolynomial (Fin m) R} (hf : TopBox D f)
    (u : Exp m) (e : ℕ) : coeff (expMon (fun i => u i + D * e)) (shift f u e) = 1 := by
  have hexp : expMon u + expMon (fun _ => D * e) = expMon (fun i => u i + D * e) := by
    ext i
    simp
  rw [shift, ← hexp, coeff_monomial_mul, one_mul, (hf.pow e).2]

/-- A fitting selection contains every column of every chosen grid shift. -/
lemma gridShift_support {D : ℕ} {M : Finset (Exp m)} {h : Exp m → ℕ}
    (hfit : Fits D M h) {f : MvPolynomial (Fin m) R}
    (hf : ∀ a ∈ f.support, ∀ i, a i ≤ D) {x : Exp m} (hx : x ∈ M)
    {a : Fin m →₀ ℕ} (ha : a ∈ (gridShift D h f x).support) : (fun i => a i) ∈ M := by
  apply (hfit x hx).2
  intro i
  have hb := support_shift_bounds hf ha i
  change x i - D * h x ≤ a i ∧ a i ≤ x i - D * h x + D * h x at hb
  have hh := (hfit x hx).1 i
  omega

private lemma gridMatrix_diag {D t : ℕ} {M : Finset (Exp m)} {h : Exp m → ℕ}
    (hfit : Fits D M h) {f : MvPolynomial (Fin m) R} (hf : TopBox D f)
    (p B : R) (x : ↥M) :
    gridMatrix D t M h f p B x x = p ^ (t - h x.val) * B ^ (∑ i, x.val i) := by
  have hx : (fun i => x.val i - D * h x.val + D * h x.val) = x.val := by
    funext i
    exact Nat.sub_add_cancel ((hfit x.val x.prop).1 i)
  have hc := coeff_shift_top hf (fun i => x.val i - D * h x.val) (h x.val)
  change coeff (expMon (fun i => x.val i - D * h x.val + D * h x.val))
    (gridShift D h f x.val) = 1 at hc
  rw [hx] at hc
  rw [gridMatrix, hc, mul_one]

private lemma gridMatrix_le {D t : ℕ} {M : Finset (Exp m)} {h : Exp m → ℕ}
    (hfit : Fits D M h) {f : MvPolynomial (Fin m) R} (hf : TopBox D f)
    {p B : R} {x y : ↥M} (hn : gridMatrix D t M h f p B x y ≠ 0) (i : Fin m) :
    y.val i ≤ x.val i := by
  have hc : coeff (expMon y.val) (gridShift D h f x.val) ≠ 0 := by
    intro hz
    exact hn (by simp [gridMatrix, hz])
  have hb := (support_shift_bounds hf.1 (mem_support_iff.mpr hc) i).2
  change expMon y.val i ≤ x.val i - D * h x.val + D * h x.val at hb
  simpa only [expMon_apply, Nat.sub_add_cancel ((hfit x.val x.prop).1 i)] using hb

private lemma perm_eq_one_of_coordinate_le {M : Finset (Exp m)} (σ : Equiv.Perm ↥M)
    (H : ∀ (x : ↥M) (i : Fin m), x.val i ≤ (σ x).val i) : σ = 1 := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  funext i
  change (σ x).val i = x.val i
  by_contra hne
  have hlt : ∑ z : ↥M, z.val i < ∑ z : ↥M, (σ z).val i :=
    Finset.sum_lt_sum (fun z _ => H z i)
      ⟨x, Finset.mem_univ _, lt_of_le_of_ne (H x i) (Ne.symm hne)⟩
  exact (ne_of_gt hlt) (Equiv.sum_comp σ (fun z : ↥M => z.val i))

/-- The exact determinant of the standard triangular grid selection. -/
theorem det_gridMatrix {D t : ℕ} {M : Finset (Exp m)} {h : Exp m → ℕ}
    (hfit : Fits D M h) (ht : ∀ x ∈ M, h x ≤ t)
    {f : MvPolynomial (Fin m) R} (hf : TopBox D f) (p B : R) :
    (gridMatrix D t M h f p B).det = p ^ (t * M.card - budget M h) * B ^ (weight M) := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ↥M)]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, gridMatrix_diag hfit hf p B]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    rw [Finset.univ_eq_attach M, Finset.sum_attach M (fun x => t - h x),
      Finset.sum_attach M (fun x => ∑ i, x i)]
    rw [Finset.sum_tsub_distrib _ ht, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm M.card t]
    rfl
  · intro σ _ hσ
    have hprod : ∏ x : ↥M, gridMatrix D t M h f p B (σ x) x = 0 := by
      by_contra hn
      apply hσ (perm_eq_one_of_coordinate_le σ fun x i => ?_)
      have hentry : gridMatrix D t M h f p B (σ x) x ≠ 0 := by
        intro hz
        exact hn (Finset.prod_eq_zero (Finset.mem_univ x) hz)
      exact gridMatrix_le hfit hf hentry i
    rw [hprod, smul_zero]
  · simp

end BoxShift
