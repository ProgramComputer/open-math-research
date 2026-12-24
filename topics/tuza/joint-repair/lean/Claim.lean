import StageStatement
import TriangleStatement

namespace TuzaJoint

/-- The requested two sets for the fixed triple, together with the
uniform consequence stated solely in terms of the graph. -/
def Claim.{u} : Prop := StageStatement.{u} ∧ TuzaUniform.Specification.Intended.{u}

end TuzaJoint
