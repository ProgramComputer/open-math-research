import MixedQuestion
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set Filter Topology
noncomputable section
namespace Mixed
variable {k n : ℕ} {f g : Fin n → ℝ → ℝ}

def mc (f g : Fin n → ℝ → ℝ) (X : Fin k → Fin n → ℝ) (u : Fin k) (i : Fin n) :=
  f i (load X i) + X u i * g i (load X i)

def Marginal (f g : Fin n → ℝ → ℝ) (X : Fin k → Fin n → ℝ) : Prop :=
  ∀ u i j, 0 < X u i → mc f g X u i ≤ mc f g X u j

lemma Regular.slope (hf : Regular f g) (i : Fin n) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g i x := by
  apply (hf.deriv i x hx).nonneg_of_monotoneOn _ (hf.inc i).monotoneOn
  apply accPt_principal_iff_nhdsWithin.mpr
  apply Filter.NeBot.mono (inferInstance : (𝓝[>] x).NeBot)
  apply nhdsWithin_mono
  intro y hy
  exact ⟨hx.trans (le_of_lt hy), ne_of_gt hy⟩

lemma Regular.mono (hf : Regular f g) (i : Fin n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : g i x ≤ g i y := by
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  exact ((hf.conv i).le_slope_of_hasDerivWithinAt hx (hx.trans hxy) h (hf.deriv i x hx)).trans
    ((hf.conv i).slope_le_of_hasDerivWithinAt hx (hx.trans hxy) h (hf.deriv i y (hx.trans hxy)))

lemma Regular.support (hf : Regular f g) (i : Fin n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : f i x + g i x * (y-x) ≤ f i y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hh := (hf.conv i).le_slope_of_hasDerivWithinAt hx hy h (hf.deriv i x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · simp
  · have hh := (hf.conv i).slope_le_of_hasDerivWithinAt hy hx h (hf.deriv i x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith

end Mixed
