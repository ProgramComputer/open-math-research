import BOffline
import BTrim

/-! Harmonic competitiveness for both bounded-storage rules. -/

namespace Shaving

theorem harmonic_guarantee : HarmonicGuarantee := by
  constructor
  · intro p s t h ht u
    exact ⟨fun hu => (total_anti p h ht).injective (hu.trans (ga_eq p h ht).symm),
      fun e => e.symm ▸ ga_eq p h ht⟩
  intro p a z
  refine ⟨online_feasible p a z, fun _ hi => (real_buy p a z hi).2, ?_⟩
  intro q b R hf hR i hi
  have hs := (balance p a z hi.le rfl).1
  have hh := harm_pos (show 0 < p.n by omega)
  exact le_trans (planned_ratio hf hR a hs hi)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (real_buy p a z hi).1 p.D)
      (zero_le_one.trans hh))

#print axioms harmonic_guarantee

end Shaving
