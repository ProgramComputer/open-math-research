import AdmissionClaim

namespace AdmissionClaim

/-- Bundle the two independently specified conclusions for a single export. -/
def Claim : Prop := LowerBound ∧ UnitSlackRefutation

end AdmissionClaim
