import LiteralCycleLengthStatement

set_option autoImplicit false
namespace RepositoryQuotientAudit

/-- The literal strict-excedance rows at each fixed minimum cycle length,
starting with the lower size equal to the cutoff. The linear factors
account for both complete root lists and the common simple zero. -/
def OriginalLongCycleExcedanceConjecture : Prop :=
  ∀ k n : ℕ, 3 ≤ k → k ≤ n → LiteralCycleLengthStatement.consecutive n k

end RepositoryQuotientAudit
