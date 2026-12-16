import PlantQuestion
import PlantSolve

/-! The true derivative recurrences and a uniform two-exception turnpike. -/
namespace Economic
noncomputable section
open Finset

lemma lag_x (b : Data) (l x u : ℝ) :
    HasDerivAt (fun s => lag b l s u) 1 x := by
  simpa [lag,cost,out,model,f] using
    (((((hasDerivAt_id' x).add_const b.d).add_const (b.m*(u-b.v))).const_add
      ((u-1)^2)).sub_const u).add_const (l*u)

lemma lag_u (b : Data) (l x u : ℝ) :
    HasDerivAt (fun v => lag b l x v) (2*(u-1)+b.m-1+l) u := by
  have h := (((((hasDerivAt_id' u).sub_const 1).pow 2).add
    ((((hasDerivAt_id' u).sub_const b.v).const_mul b.m).const_add (x+b.d))).sub
    (hasDerivAt_id' u)).add ((hasDerivAt_id' u).const_mul l)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  exact h

theorem plan_adj (b : Data) (N : ℕ) : Adjoint b N (plan b N) := by
  constructor
  · simpa [plan] using (hasDerivAt_id' ((plan b N).x N)).const_mul b.L
  intro i hi
  constructor
  · rw [show (plan b N).lam i = 1 from ite_eq_right hi.ne]
    exact lag_x b _ _ _
  · have he : 2*((plan b N).u i - 1) + b.m - 1 + (plan b N).lam (i+1) = 0 := by
      simp only [plan, input, center]
      split <;> ring
    exact he ▸ lag_u b ((plan b N).lam (i+1)) ((plan b N).x i) ((plan b N).u i)

theorem target (b : Data) : steady b (center b) (center b) 1 := by
  refine ⟨rfl, by simp [g], ⟨lag_x b _ _ _, ?_⟩, ?_, ?_⟩
  · have hu := lag_u b 1 (center b) (center b)
    rwa [show 2*(center b-1)+b.m-1+1 = 0 by unfold center; ring] at hu
  · simp [g]
  · intro w v hw _
    change w = v at hw
    subst w
    have eq : cost (out b v v) v - cost (out b (center b) (center b)) (center b) =
        (v - center b)^2 := by
      unfold cost out model center
      ring
    constructor
    · linarith only [eq,sq_nonneg (v-center b)]
    · intro h
      have hv : v = center b := sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by linarith only [eq,h,sq_nonneg (v-center b)]))
      exact ⟨hv,hv⟩

theorem uniform : Turnpike := by
  intro d m v
  refine ⟨1-m/2,1-m/2,1,?_⟩
  intro w L
  let b : Data := ⟨w,d,m,v,L⟩
  refine ⟨target b,?_⟩
  intro N
  refine ⟨⟨plan b N,solve b N,plan_adj b N⟩,?_⟩
  intro p hp hd
  apply le_trans _ (show ({0,N-1} : Finset ℕ).card ≤ 2 by
    exact (card_insert_le _ _).trans (by simp))
  apply card_le_card
  intro i hi
  obtain ⟨hi,hbad⟩ := mem_filter.mp hi
  have hlt := mem_range.mp hi
  by_contra hc
  simp only [mem_insert,mem_singleton,not_or] at hc
  have hx : p.x i = center b := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.1
    have hdyn : p.x (j+1) = p.u j := (hp.1.2 j (by omega)).1
    rw [hdyn,unique_input b N hp j (by omega)]
    simp [input,show j+1 ≠ N by omega]
  have hu : p.u i = center b := by
    rw [unique_input b N hp i hlt]
    simp [input,show i+1 ≠ N by omega]
  have hl : p.lam i = 1 := ((hd.2 i hlt).1).unique
    (lag_x b (p.lam (i+1)) (p.x i) (p.u i))
  exact hbad.elim (fun hn => hn hx) (fun h => h.elim (fun hn => hn hu) (fun hn => hn hl))

end
end Economic
