import FinitePrefixIntervalSound
import OriginalPhaseTail
import AngularPlacementGeometry

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real Polynomial
open OpenMathResearch.LongCycleExcedances FinitePrefix FiniteSigns

/-- The four signs of each early modulus window can be checked using
different prefix lengths at different ranks. -/
theorem original_phase_window_of_prefix_signs {n k a b bits i : ℕ} (hk : 2 ≤ k)
    (p q : List ℕ) (hord : a < b)
    (hp : ∀ j < p.length, (coefficient p j:ℝ) = (canonicalReducedRow n k).coeff j)
    (hq : ∀ j < q.length, (coefficient q j:ℝ) = (canonicalReducedRow (n+1) k).coeff j)
    (hL : intervalOK n p a a bits (odd i) = true)
    (hR : intervalOK n p b b bits (!odd i) = true)
    (hsL : intervalOK (n+1) q a a bits (odd (i+1)) = true)
    (hsR : intervalOK (n+1) q b b bits (odd (i+1)) = true) :
    intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX (i+1)
      (dyadicModulus a bits) (dyadicModulus b bits) := by
  have pl := original_sign_on_interval hk p hp a a bits _ hL ⟨le_rfl,le_rfl⟩
  have pr := original_sign_on_interval hk p hp b b bits _ hR ⟨le_rfl,le_rfl⟩
  have sl := original_sign_on_interval hk q hq a a bits _ hsL ⟨le_rfl,le_rfl⟩
  have sr := original_sign_on_interval hk q hq b b bits _ hsR ⟨le_rfl,le_rfl⟩
  let L := dyadicModulus a bits
  let U := dyadicModulus b bits
  have hsign : FiniteSigns.sign (!odd i) = -FiniteSigns.sign (odd i) := by
    cases odd i <;> norm_num [FiniteSigns.sign]
  have hsquare : FiniteSigns.sign (odd i)*FiniteSigns.sign (odd i) = 1 := by
    cases odd i <;> norm_num [FiniteSigns.sign]
  rw [hsign,neg_mul,neg_pos] at pr
  have product := mul_neg_of_pos_of_neg pl pr
  have combine : (FiniteSigns.sign (odd i)*(canonicalReducedRow n k).eval (-L))*
      (FiniteSigns.sign (odd i)*(canonicalReducedRow n k).eval (-U)) =
      (canonicalReducedRow n k).eval (-L)*(canonicalReducedRow n k).eval (-U) := by
    calc
      _ = (FiniteSigns.sign (odd i)*FiniteSigns.sign (odd i))*
          ((canonicalReducedRow n k).eval (-L)*(canonicalReducedRow n k).eval (-U)) := by ring
      _ = _ := by rw [hsquare,one_mul]
  change (FiniteSigns.sign (odd i)*(canonicalReducedRow n k).eval (-L))*
      (FiniteSigns.sign (odd i)*(canonicalReducedRow n k).eval (-U)) < 0 at product
  rw [combine] at product
  have hLU : L < U := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hord)
  rw [sign_odd, show canonicalReducedRow (n+1) k = (enumerator (n+1) k).divX from rfl] at sl sr
  exact ⟨Or.inr ⟨hLU,product⟩,sl,sr⟩

/-- Exact dyadic comparison to the single lower entrance fence. -/
theorem dyadic_before_phase_entrance {n e u bits : ℕ} (hn : 0 < n)
    (f : AngularFence) (hf : f.OK = true) (ha : f.a*n = e*f.b)
    (hcap : u*2^f.d ≤ f.l*2^bits) :
    dyadicModulus u bits < exp (-angleCoordinate (integerPhaseAngle n e)) := by
  apply lt_of_le_of_lt _ (angularFence_original_phase hn f hf ha).1
  unfold dyadicModulus
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast hcap

#print axioms original_phase_window_of_prefix_signs
#print axioms dyadic_before_phase_entrance
end RepositoryQuotientAudit
