import Separation

/-! Aggregate the costs of the single-center tests on one side.
If a group's selected site at the common profile is zero,
distinctness forces every agent on the opposite side to travel. -/
noncomputable section
namespace TwoFacility.Lower.Geometry
open Finset
variable {X : Type} {a b : ℕ} (L : Geometry X)
variable {ε : ℝ} {z : X}

theorem test_sum (i : Fin a) (t : C) :
    L.bill (L.test z i) t = L.d z (L.leaf t) +
      ((a : ℝ) - 1) * L.d (L.leaf 2) (L.leaf t) := by
  let c := L.d (L.leaf 2) (L.leaf t)
  let u := L.d z (L.leaf t)
  calc
    _ = ∑ j : Fin a, (c + if j = i then u - c else 0) := by
      unfold bill
      apply sum_congr rfl
      intro j _
      by_cases e : j = i <;> simp [test,e,u,c]
    _ = _ := by
      rw [sum_add_distrib]
      simp [u,c]
      ring

theorem test_cmp (A : StarData L z ε) (i : Fin a) (b : ℕ) :
    L.bill (L.test z i) 2 + L.bill (L.fixed b) 0 = 1 + 2 * ε := by
  unfold fixed
  rw [test_sum, constant_bill, A.center, (L.zero _ _).mpr rfl, (L.zero _ _).mpr rfl]
  norm_num

theorem tests_bound (A : StarData L z ε)
    (f g : (Fin a → X) → C)
    (hf : L.honest f) (hfg : ∀ x, f x ≠ g x)
    (hr : ∀ t : C, t ≠ 0 → t ∈ Set.range f)
    (b : ℕ) :
    (f (L.fixed a) = 0 ∨ f (L.fixed a) = 1) ∧
    a + 2 * ((a : ℝ) - 1) + (if f (L.fixed a) = 0 then 2 * (b : ℝ) else 0) ≤
      ∑ i : Fin a, (L.bill (L.test z i) (f (L.test z i)) +
        L.bill (L.fixed b) (g (L.test z i))) := by
  obtain ⟨hc,i,hi⟩ := L.select A f hf hr
  refine ⟨hc,?_⟩
  have h1 : (1 : ℕ) ≤ a := Nat.zero_lt_of_lt i.isLt
  have ha : (0 : ℝ) ≤ a - (1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast h1)
  let T := fun j => L.bill (L.test z j) (f (L.test z j)) +
        L.bill (L.fixed b) (g (L.test z j))
  have hbase (j : Fin a) : 1 ≤ T j := by
    unfold T
    rw [test_sum]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (A.one _) (mul_nonneg ha (L.nd _ _))) (L.bill_nn _ _)
  have hbig : 1 + 2 * ((a : ℝ) - 1) +
      (if f (L.fixed a) = 0 then 2 * (b : ℝ) else 0) ≤ T i := by
    unfold T
    rw [test_sum,hi]
    apply add_le_add
    · apply add_le_add (A.one _)
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (A.two (by rcases hc with h | h <;> rw [h] <;> decide)) ha
    · split
      next he =>
        unfold fixed
        rw [constant_bill, mul_comm 2]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg b)
        have hg := hfg (L.test z i)
        rw [hi,he] at hg
        exact A.two hg
      next => exact L.bill_nn _ _
  have ht : T i - 1 ≤ ∑ j, (T j - 1) :=
    single_le_sum (f := fun j => T j - 1) (fun j _ => sub_nonneg.mpr (hbase j)) (mem_univ i)
  rw [sum_sub_distrib] at ht
  have hsum : (∑ _ : Fin a, (1:ℝ)) = a := by simp
  rw [hsum] at ht
  change _ ≤ ∑ j, T j
  linarith only [ht,hbig]

end TwoFacility.Lower.Geometry
end
