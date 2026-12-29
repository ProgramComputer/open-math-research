import Forced
import Tests

/-! Each deterministic draw can privilege a different group. Weighting each
individual test by the size of its group makes the lower bound invariant
under exchanging the two privileged choices. -/

noncomputable section
namespace TwoFacility.Lower.Geometry
open Finset
variable {X : Type} {a b : ℕ} (L : Geometry X)
variable {ε : ℝ} {z : X}

def left (z : X) (b : ℕ) (i : Fin a) : Voters a b → X :=
  Sum.elim (L.test z i) (L.fixed b)

def right (z : X) (a : ℕ) (i : Fin b) : Voters a b → X :=
  Sum.elim (L.fixed a) (L.test z i)

def combined (z : X) (m : Rule a b X) : ℝ :=
  (a:ℝ) * (∑ i, (L.game a b).social (L.left z b i) (m (L.left z b i))) +
  (b:ℝ) * (∑ i, (L.game a b).social (L.right z a i) (m (L.right z a i)))

def penalty (a b : ℕ) : ℝ :=
  3 * ((a:ℝ)^2 + (b:ℝ)^2) + 2 * ((a:ℝ)*b - ((a:ℝ) + b))

theorem hard_draw (A : StarData L z ε) (m : Rule a b X)
    (hsp : (L.game a b).SP m) (hs : L.exactSites m) :
    penalty a b ≤ L.combined z m := by
  let lf := fun u => (m (Sum.elim u (L.fixed b))).val.1
  let lg := fun u => (m (Sum.elim u (L.fixed b))).val.2
  let rf := fun v => (m (Sum.elim (L.fixed a) v)).val.2
  let rg := fun v => (m (Sum.elim (L.fixed a) v)).val.1
  have hl := L.tests_bound A lf lg (L.left_rule m hsp _)
    (fun _ => (m _).property) (fun k hk => ⟨fun _ => L.leaf k,(hs k 0 hk).1⟩) b
  have hr := L.tests_bound A rf rg (L.right_rule m hsp _)
    (fun _ => Ne.symm (m _).property) (fun k hk => ⟨fun _ => L.leaf k,(hs 0 k (Ne.symm hk)).2⟩) a
  have hdiff : lf (L.fixed a) ≠ rf (L.fixed b) := (m _).property
  have lam := mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg a)
  have ram := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg b)
  have hm := add_le_add lam ram
  have cc : L.combined z m =
      a * (∑ i : Fin a, (L.bill (L.test z i) (lf (L.test z i)) +
        L.bill (L.fixed b) (lg (L.test z i)))) +
      b * (∑ i : Fin b, (L.bill (L.test z i) (rf (L.test z i)) +
        L.bill (L.fixed a) (rg (L.test z i)))) := by
    unfold combined left right
    simp only [split]
    congr 2
    apply sum_congr rfl
    intro i _
    exact add_comm _ _
  rw [cc]
  refine le_trans ?_ hm
  unfold penalty
  rcases hl.1 with hl0 | hl1
  · have hr1 : rf (L.fixed b) = 1 := hr.1.resolve_left (fun h => hdiff (hl0.trans h.symm))
    simp only [hl0,hr1,ite_true, show (1:C) ≠ 0 by decide, ite_false]
    exact le_of_eq (by ring)
  · have hr0 : rf (L.fixed b) = 0 := hr.1.resolve_right (fun h => hdiff (hl1.trans h.symm))
    simp only [hl1,hr0,ite_true, show (1:C) ≠ 0 by decide, ite_false]
    exact le_of_eq (by ring)

end TwoFacility.Lower.Geometry
end
