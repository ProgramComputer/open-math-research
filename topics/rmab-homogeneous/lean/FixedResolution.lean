import FixedClaim
import FixedMixing
import FixedSafe
import FixedGains

/-! Compare the two rates at one common start and specialize (11). -/
noncomputable section
namespace FixedArm

theorem resolution : Separation := by
  refine ⟨valid_ok, mixing_ok, relaxation_ok, ?_, ?_⟩
  · intro b hb
    refine ⟨benchmark b hb, ?_⟩
    intro τ hτ
    refine ⟨first_exists b τ hb hτ, ?_⟩
    intro π hp hf
    have bound := finite_first hb hp hf
    exact ⟨bound, fun _ hg => limit_upper (by rw [start_length]; omega) bound hg⟩
  · intro m hm π hp s hs
    have bound := finite_global hp s hs
    refine ⟨bound, ?_⟩
    intro g hg
    have pos : 0 < m := by omega
    have h := limit_upper (by rw [hs]; positivity) bound hg
    have hm' : (30000:ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨h, lt_of_le_of_lt h ?_⟩
    have hp' : (0:ℝ) < m := Nat.cast_pos.mpr pos
    field_simp
    linarith

#print axioms resolution
end FixedArm
