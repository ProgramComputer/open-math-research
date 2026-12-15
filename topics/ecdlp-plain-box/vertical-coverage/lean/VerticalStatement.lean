import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod

/-! The order-two chord problem stated directly in affine coordinates. -/
namespace Prescribed
open Finset
variable {p : ℕ} [Fact p.Prime]

def represented (A B : ZMod p) (S : Finset (ZMod p)) (R : ZMod p × ZMod p) : Prop :=
  R.2^2 = R.1^3 + A*R.1 + B ∧
  ∃ x ∈ S, ∃ u ∈ S, x ≠ u ∧
    ∃ y v : ZMod p, y^2 = x^3 + A*x + B ∧ v^2 = u^3 + A*u + B ∧
      R.1 = ((v-y)/(u-x))^2 - x - u ∧
      R.2 = (v-y)/(u-x) * (x-R.1) - y

noncomputable def targets (A B : ZMod p) (S : Finset (ZMod p)) : Finset (ZMod p × ZMod p) := by
  classical
  exact univ.filter (represented A B S)

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ (A : ZMod p) (S : Finset (ZMod p)), 24 ≤ S.card → S.card^2 ≤ p →
      ∀ T : ℕ, S.card^2 * (univ.filter fun B : ZMod p => (targets A B S).card ≤ T).card ≤
        (12*S.card + 5120*T)*p

end Prescribed
