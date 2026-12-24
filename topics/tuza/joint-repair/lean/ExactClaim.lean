import TriangleStatement
import UniformRepair

namespace TuzaJoint

/-- The uniform estimate in the direct language of the graph question. -/
theorem direct : TuzaUniform.Specification.Intended :=
  TuzaUniform.Specification.from_numbers uniformRepair

#print axioms direct
#print direct
end TuzaJoint
