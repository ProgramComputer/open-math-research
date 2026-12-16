import PlantStatement
import PlantJets
import PlantShape
import PlantAttract
import PlantRun

namespace Economic
noncomputable section

theorem nominal : TrueOpt model 1 := by
  refine ⟨⟨rfl,rfl,by simp [g]⟩,?_⟩
  rintro x u y ⟨hx,hy,_⟩
  subst y
  change x = u at hx
  subst x
  simp only [cost,model]
  constructor
  · linarith [sq_nonneg (u-1)]
  intro h
  have hu : u = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (u-1)]))
  exact ⟨hu,hu,hu⟩

theorem resolution : Claim := by
  refine ⟨?_,?_⟩
  · intro x d w e u v
    simp [observe, model, f]
    ring
  have model_d : deriv model = fun _ => 1 :=
    funext fun x => (hasDerivAt_id' x).deriv
  have hm := map_facts model contDiff_id
  constructor
  · refine ⟨uniform,hm,nominal,?_⟩
    intro a ha
    have hp := map_facts _ (peak_smooth a)
    have hf := map_facts _ (flat_smooth a)
    refine ⟨hp,hf,peak_local a ha,flat_local a ha,?_⟩
    intro σ _ _ n hn
    have hs := converges hn
    refine ⟨trace (2*n),trajectory hm (fun x _ => ⟨rfl,by rw [model_d]⟩) σ hn,
      trajectory hp (peak_jet a) σ hn,
      trajectory hf (fun x hx => ⟨(flat_jet a x hx).1,(flat_jet a x hx).2.1⟩) σ hn,
      ?_,hs,⟨1,nominal,hs.2.2.2.1,hs.2.2.1⟩,bad_limit hs (peak_lower a ha) ?_ ?_,
      bad_limit hs (flat_lower a ha) ?_ ?_⟩
    · intro k
      have hv : (trace (2*n) k).b.v = 0 ∨ (trace (2*n) k).b.v = 1 := by
        simp only [trace,frame]
        split <;> simp
      rw [(flat_jet a _ hv).2.2,model_d,deriv_const']
    · norm_num [value,cost,peak,z]
      linarith
    · norm_num [peak,z]
      linarith
    · norm_num [value,cost,flat,z]
      linarith
    · norm_num [flat,z]
      linarith
  · intro a _
    have h := flat_jet a 1 (Or.inr rfl)
    apply attract _ h.2.1
    rw [← h.2.2]
    have hd : DifferentiableAt ℝ (deriv (flat a)) 1 := by
      rw [flat_deriv]
      unfold z
      fun_prop
    exact hd.hasDerivAt

#print axioms resolution
end
end Economic
