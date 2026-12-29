import GaussianIntegrability
import GaussianComparison

namespace Sensor

theorem resolution : Claim :=
  ⟨send, readPacket, sendMeas, readMeas, newInt, oldInt, improvement newInt oldInt⟩

#print axioms resolution
end Sensor
