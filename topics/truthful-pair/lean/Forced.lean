import Sides

/-! If the two groups occupy distinct sites, an exact placement costs
zero. Every positive-weight rule must then choose that placement. -/

noncomputable section
namespace TwoFacility.Lower.Geometry
open Finset

variable {X : Type} (L : Geometry X) {a b : ℕ} {J : Type}

def exactSites (m : Rule a b X) : Prop :=
  ∀ i j : C, i ≠ j →
    let o := m (Sum.elim (fun _ => L.leaf i) (fun _ => L.leaf j))
    o.val.1 = i ∧ o.val.2 = j

theorem forced (ha : 0 < a) (hb : 0 < b) (s : Finset J) (w : J → ℝ)
    (m : J → Rule a b X) (r : ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (bound : ∀ (x : Voters a b → X) (o : O),
      (∑ j ∈ s, w j * (L.game a b).social x (m j x)) ≤ r * (L.game a b).social x o)
    {j : J} (hj : j ∈ s) (hp : 0 < w j) : L.exactSites (m j) := by
  intro i k hik
  let u := fun _ : Fin a => L.leaf i
  let v := fun _ : Fin b => L.leaf k
  let x := Sum.elim u v
  let o : O := ⟨(i, k), hik⟩
  have hz : (L.game a b).social x o = 0 := by
    simp [x, L.split, u, v, o, L.constant_bill, (L.zero _ _).mpr rfl]
  have hsum := bound x o
  rw [hz, mul_zero] at hsum
  have hterm : w j * (L.game a b).social x (m j x) ≤ 0 :=
    (single_le_sum (f := fun t => w t * (L.game a b).social x (m t x))
      (fun t ht => mul_nonneg (hw t ht) ((L.game a b).social_nonneg x (m t x))) hj).trans hsum
  have hc := nonpos_of_mul_nonpos_right hterm hp
  rw [L.split] at hc
  exact ⟨L.bill_zero ha i _ ((le_add_of_nonneg_right (L.bill_nn v _)).trans hc),
    L.bill_zero hb k _ ((le_add_of_nonneg_left (L.bill_nn u _)).trans hc)⟩

end TwoFacility.Lower.Geometry
end
