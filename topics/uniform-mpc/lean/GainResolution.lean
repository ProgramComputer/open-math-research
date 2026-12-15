import GainTracking
import GainRun
import GainValid
import GainFailure

namespace Gain

theorem obstruction : Example.Obstruction := by
  refine ⟨Example.valid, Example.solvable, Example.runs, Example.lower, ?_⟩
  rintro ⟨N,G,hG,h⟩
  obtain ⟨b,hb⟩ := exists_nat_gt (4*G)
  let n := N + b + 1
  have hn : 0 < n := by unfold n; omega
  obtain ⟨C,_,ha⟩ := h (n+1) (by unfold n; omega) (by omega)
  obtain ⟨x,z,u,hr,hx,hz⟩ := Example.runs n (Example.impulse n)
  have fail := (Example.lower n hn x z u hr hx hz).2.2.2 C G (ha _ _ _ _ hr 2)
  have hbn : (b:ℝ) ≤ n := by exact_mod_cast (show b ≤ n by unfold n; omega)
  have hnn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith only [fail, hbn, hb, hnn]

theorem original_domain : InDomain := by
  intro P W U Y _ _ _ _ _ _ _ _ A R
  obtain ⟨N,C,G,hC,hG,h⟩ := (tracking A (id : W → W) (fun _ _ => rfl) R).2.2
  refine ⟨N,C,G,hC,hG,?_⟩
  intro n x z u η O hn hu hx hl hh ho
  have near (t : ℕ) : nearest id (z t).2 (z t).2 := by
    intro v
    simp only [id_eq, dist_self]
    exact dist_nonneg
  exact h n x z (fun t => (z t).2) u η O hn near hu hx hl hh ho

/-- A domain-sensitive resolution of the uniform noise gain question. -/
theorem resolution : Remark12 := ⟨original_domain, tracking, obstruction⟩

#print axioms resolution

end Gain
