import PlantTurnpike

/-! A common log with the prescribed zero initialization. -/
namespace Economic
noncomputable section
open Filter Topology

theorem map_facts (P : ℝ → ℝ) (hp : ContDiff ℝ ⊤ P) : Maps P := by
  refine ⟨hp, ?_, ?_, fun u => (hp.differentiable (by simp) u).hasDerivAt, ?_⟩
  · simp [f]
  · simp [f, H, model]
  · exact fun d u => (hasDerivAt_id' u).add_const d

def frame (N : ℕ) (t : ℝ) : Frame :=
  ⟨t,t,t,0,⟨t,0,0,t,t⟩,plan ⟨t,0,0,t,t⟩ N,1⟩

def trace (N k : ℕ) := frame N (if k = 0 then 0 else 1)

theorem trajectory {P : ℝ → ℝ} (hp : Maps P)
    (hj : ∀ x, x = 0 ∨ x = 1 → P x = x ∧ deriv P x = 1)
    (σ : ℝ) {n : ℕ} (hn : 2 ≤ n) : Run P σ (2*n) (trace (2*n)) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k
  let t : ℝ := if k = 0 then 0 else 1
  have ht : t = 0 ∨ t = 1 := by unfold t; split <;> simp
  obtain ⟨hP,hg⟩ := hj t ht
  have hd := hp.2.2.2.1 t
  rw [hg] at hd
  have hh := (hp.2.2.2.2 0 t).deriv
  change Update P σ (2*n) (frame (2*n) t) (frame (2*n) 1)
  refine ⟨hP.symm,?_,?_,solve _ _,plan_adj _ _,?_,?_,rfl,?_,?_,hd,?_⟩ <;>
    simp [frame, err, f, model, plan, input, center, hh,
      show 1 ≠ 2*n by omega, show 2*n/2 = n by omega,
      show n+1 ≠ 2*n by omega, show n ≠ 2*n by omega]

theorem converges {n : ℕ} (hn : 2 ≤ n) : Settles (trace (2*n)) := by
  have he : ∀ k ≥ 1, trace (2*n) k = frame (2*n) 1 := by
    intro k hk
    simp [trace,show k ≠ 0 by omega]
  have hu : (frame (2*n) 1).p.u 0 = 1 := by
    simp [frame,plan,input,center,show 1 ≠ 2*n by omega]
  have ht (g : Frame → ℝ) (h : g (frame (2*n) 1) = 1) :
      Tendsto (fun k => g (trace (2*n) k)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [he k hk,h]
  refine ⟨he,ht Frame.plant rfl,ht Frame.y rfl,ht (fun a => a.p.u 0) hu,
    ht (fun a => a.b.v) rfl,ht (fun a => a.b.L) rfl,?_⟩
  intro k hk
  rw [he k hk]
  exact ⟨by simpa [center,frame] using target (frame (2*n) 1).b, by simp [out,frame,model]⟩

theorem bad_limit {P : ℝ → ℝ} {a : ℝ} {r : ℕ → Frame} (hs : Settles r)
    (ho : ∀ x, x ≠ 2 → value P 2 < value P x) (hg : a < value P 1 - value P 2)
    (hy : P 2 ≠ 1) : Fails P a r := by
  have ht : TrueOpt P 2 := by
    refine ⟨⟨rfl,rfl,by simp [g]⟩,?_⟩
    intro x u y he
    obtain ⟨hx,rfl,_⟩ := he
    change x = u at hx
    subst x
    by_cases hu : u = 2
    · subst u
      simp
    · exact ⟨(ho u hu).le,fun h => False.elim ((ho u hu).not_ge h)⟩
  have hi : ¬ Tendsto (fun k => (r k).p.u 0) atTop (𝓝 2) := fun h =>
    (by norm_num : (1:ℝ) ≠ 2) (tendsto_nhds_unique hs.2.2.2.1 h)
  refine ⟨ht,hg,hi,fun h => hy (tendsto_nhds_unique h hs.2.2.1),?_⟩
  rintro ⟨v,hv,hi',_⟩
  have hv2 := (ht.2 _ _ _ hv.1).2 (hv.2 _ _ _ ht.1).1
  exact hi (hv2.1 ▸ hi')

end
end Economic
