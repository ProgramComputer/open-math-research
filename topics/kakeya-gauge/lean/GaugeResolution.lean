import GaugeSweep
import GaugePlane

namespace Needle

theorem resolution : Claim := by
  obtain ⟨t, ht, ha⟩ := schedule
  exact plane (graphs t) (graphs_compact t ht) (graphs_tracks t ht) (covers t ht ha)

#print axioms resolution
end Needle
