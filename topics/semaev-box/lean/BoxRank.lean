import BoxDet
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators

namespace BoxShift

private theorem sum_eq_sum_card_layers {α : Type*} (S : Finset α) (d : α → ℕ) (L : ℕ)
    (hL : ∀ a ∈ S, d a ≤ L) :
    (∑ a ∈ S, d a) = ∑ j ∈ Finset.range L, (S.filter fun a => j < d a).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.card_filter]
  have heq : (Finset.range L).filter (fun j => j < d a) = Finset.range (d a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hj => ⟨hj.trans_le (hL a ha), hj⟩⟩
  rw [heq, Finset.card_range]

/-- The weighted bound for shifts with distinct upper corners also bounds
every linearly independent family of shifts that budgets whole boxes. -/
theorem independent_shift_upper {m D : ℕ} {ι : Type*} [Fintype ι]
    (upper : Upper m D) (M : Finset (Exp m)) (f : MvPolynomial (Fin m) ℚ)
    (hf : ∀ a ∈ f.support, ∀ i, a i ≤ D)
    (u : ι → Exp m) (k : ι → ℕ)
    (hbox : ∀ s y, (∀ i, u s i ≤ y i ∧ y i ≤ u s i + D * k s) → y ∈ M)
    (hli : LinearIndependent ℚ (fun s => shift f (u s) (k s))) :
    capacity m D * (∑ s, k s) ≤ 2 * weight M := by
  classical
  let L := (Finset.univ : Finset ι).sup k
  have hL (s : ι) : k s ≤ L := Finset.le_sup (f := k) (Finset.mem_univ s)
  let feasible (e : ℕ) (x : Exp m) : Prop :=
    (∀ i, D * e ≤ x i) ∧
      ∀ y : Exp m, (∀ i, y i ≤ x i ∧ x i ≤ y i + D * e) → y ∈ M
  let h (x : Exp m) : ℕ := Nat.findGreatest (fun e => feasible e x) L
  have hfit : Fits D M h := by
    intro x hx
    apply Nat.findGreatest_spec (P := fun e => feasible e x) (Nat.zero_le L)
    refine ⟨fun i => by simp, fun y hy => ?_⟩
    have heq : y = x := funext fun i => le_antisymm (hy i).1 (by simpa using (hy i).2)
    exact heq ▸ hx

  have layer (j : ℕ) (hj : j < L) :
      ((Finset.univ : Finset ι).filter fun s => j < k s).card ≤
        (M.filter fun x => j < h x).card := by
    let rows := (Finset.univ : Finset ι).filter fun s => j < k s
    let corners := M.filter fun x => j < h x
    let e := j + 1
    have hdepth (s : rows) : e ≤ k s.val :=
      Nat.succ_le_of_lt (Finset.mem_filter.mp s.property).2
    let q (s : rows) := shift f (u s.val) (k s.val - e)

    -- Divide the rows by their common polynomial factor.
    have hfactor (s : rows) : q s * f ^ e = shift f (u s.val) (k s.val) := by
      change shift f (u s.val) (k s.val - e) * f ^ e = _
      rw [shift, mul_assoc, ← pow_add, Nat.sub_add_cancel (hdepth s)]
      rfl
    have hqi : LinearIndependent ℚ q := by
      apply LinearIndependent.of_comp (LinearMap.mulRight ℚ (f ^ e))
      have hr := hli.comp (fun s : rows => s.val) Subtype.val_injective
      simpa only [Function.comp_def, LinearMap.mulRight_apply, hfactor] using hr

    -- Translating each supported exponent by the side of the removed box
    -- gives an admissible upper corner for that depth.
    have hcorner (s : rows) {a : Fin m →₀ ℕ} (ha : a ∈ (q s).support) :
        (fun i => a i + D * e) ∈ corners := by
      let x : Exp m := fun i => a i + D * e
      have hbounds (i : Fin m) := support_shift_bounds hf ha i
      have hside : D * (k s.val - e) + D * e = D * k s.val := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (hdepth s)]
      have hdown (y : Exp m) (hy : ∀ i, y i ≤ x i ∧ x i ≤ y i + D * e) : y ∈ M := by
        apply hbox s.val y
        intro i
        have hlo := (hbounds i).1
        have hhi := (hbounds i).2
        obtain ⟨hylo, hyhi⟩ := hy i
        dsimp [x] at hylo hyhi
        omega
      have hx : x ∈ M := hdown x (fun i => ⟨le_rfl, Nat.le_add_right _ _⟩)
      have hfeasible : feasible e x :=
        ⟨fun i => Nat.le_add_left _ _, hdown⟩
      have hmax : e ≤ h x := Nat.le_findGreatest (Nat.succ_le_of_lt hj) hfeasible
      exact Finset.mem_filter.mpr ⟨hx, hmax⟩

    -- Coefficients at the translated corners determine every linear
    -- combination of these quotient rows.
    let v (s : rows) (x : corners) :=
      (q s).coeff (expMon (fun i => x.val i - D * e))
    have hvi : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hqi c
      apply MvPolynomial.ext
      intro a
      by_cases ha : ∃ s : rows, a ∈ (q s).support
      · obtain ⟨s, hs⟩ := ha
        let x : corners := ⟨fun i => a i + D * e, hcorner s hs⟩
        have he : expMon (fun i => x.val i - D * e) = a := by
          ext i
          simp [x]
        simpa only [v, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, he,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
          congrFun hc x
      · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        apply Finset.sum_eq_zero
        intro s _
        rw [MvPolynomial.notMem_support_iff.mp (fun hs => ha ⟨s, hs⟩), smul_zero]
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      hvi.fintype_card_le_finrank

  have htotal : (∑ s, k s) ≤ budget M h := by
    rw [sum_eq_sum_card_layers Finset.univ k L (fun s _ => hL s), budget,
      sum_eq_sum_card_layers M h L (fun _ _ => Nat.findGreatest_le L)]
    exact Finset.sum_le_sum fun j hj => layer j (Finset.mem_range.mp hj)
  exact (Nat.mul_le_mul_left (capacity m D) htotal).trans (upper M h hfit)

end BoxShift
