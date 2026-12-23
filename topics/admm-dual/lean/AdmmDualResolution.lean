import AdmmDualValue
import AdmmDualBridge

/-! The first conjectured inequality following Example 3, printed p. 261. -/
namespace Admm

theorem dual_comparison : DualClaim := dual_bridge dual_estimate

theorem dual_resolution : DualInfimumClaim := toInfimum dual_comparison

#print axioms dual_estimate
#print axioms dual_comparison
#print axioms dual_resolution
end Admm
