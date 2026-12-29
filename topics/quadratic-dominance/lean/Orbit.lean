import Aggregate
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-! Use every relabeling of each resource type. Duplicating each resource
and rescaling all costs by the same positive factor preserves the ratio. -/
noncomputable section
namespace Congestion
open Finset
variable {I K : Type}

abbrev Resource (I K : Type) := K × Equiv.Perm I

def orbit (a : K → I → Bool) : Profile I (Resource I K) :=
  fun i e => a e.1 (e.2 i)

def game (a b : K → I → Bool) (W : K → ℝ) (hw : ∀ k, 0 ≤ W k) :
    Game I (Resource I K) where
  allowed i x := x = orbit a i ∨ x = orbit b i
  coeff e j := if j = 2 then W e.1 else 0
  nonneg e j := by split; exact hw _; exact le_rfl

def move (π : Equiv.Perm I) : Equiv.Perm (Resource I K) where
  toFun e := (e.1, π.symm.trans e.2)
  invFun e := (e.1, π.trans e.2)
  left_inv e := by
    refine Prod.ext ?_ ?_
    · rfl
    ext i
    change e.2 (π.symm (π i)) = e.2 i
    rw [Equiv.symm_apply_apply]
  right_inv e := by
    refine Prod.ext ?_ ?_
    · rfl
    ext i
    change e.2 (π (π.symm i)) = e.2 i
    rw [Equiv.apply_symm_apply]

lemma move_orbit (a : K → I → Bool) (π : Equiv.Perm I) (i : I) (e : Resource I K) :
    orbit a (π i) (move π e) = orbit a i e := by
  change a e.1 (e.2 (π.symm (π i))) = a e.1 (e.2 i)
  rw [Equiv.symm_apply_apply]

variable [Fintype I] [DecidableEq I]

lemma move_seen (a b : K → I → Bool) (s : I → Bool) (π : Equiv.Perm I)
    (i : I) (e : Resource I K) :
    seen (mix (orbit a) (orbit b) s) (π i) (move π e) =
      seen (mix (orbit a) (orbit b) (fun j => s (π j))) i e := by
  unfold seen
  congr 1
  symm
  apply sum_equiv π
  · intro j
    simp [π.injective.eq_iff]
  · intro j _
    unfold mix
    split <;> rw [move_orbit]

variable [Fintype K]

lemma move_cost (a b c : K → I → Bool) (W : K → ℝ) (hw : ∀ k, 0 ≤ W k)
    (s : I → Bool) (π : Equiv.Perm I) (i : I) :
    cost (game a b W hw) i (orbit c i) (mix (orbit a) (orbit b) (fun j => s (π j))) =
    cost (game a b W hw) (π i) (orbit c (π i)) (mix (orbit a) (orbit b) s) := by
  unfold cost
  apply Fintype.sum_equiv (move π)
  intro e
  simp only [move_orbit,move_seen]
  rfl

lemma symmetry (a b : K → I → Bool) (W : K → ℝ) (hw : ∀ k, 0 ≤ W k)
    (s : I → Bool) (π : Equiv.Perm I) (i : I) :
    diff (game a b W hw) (orbit a) (orbit b) i (fun j => s (π j)) =
      diff (game a b W hw) (orbit a) (orbit b) (π i) s := by
  unfold diff
  rw [move_cost,move_cost]

end Congestion
