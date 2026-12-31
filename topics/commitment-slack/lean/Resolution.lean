import Joint
import Weights

noncomputable section
namespace AdmissionClaim

/-- Increase the scale until the strict coefficient gap absorbs both
the finite losses of the six rows and the additive constant. -/
theorem lower : LowerBound := by
  intro m hm A c hc hc' B
  have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pd : 0 < (1151-575*c)*m := mul_pos (by linarith) pm
  obtain ⟨T,hT⟩ := exists_gt (max (4:ℝ) ((1578*m + 143*B)/((1151-575*c)*m)))
  obtain ⟨ht,hs⟩ := max_lt_iff.mp hT
  have big := (div_lt_iff₀ pd).mp hs
  obtain ⟨xs,hx,he,len,data,pack⟩ := make_prefix ht m le_rfl
  have seed : Seed m T xs := ⟨hx,he,pack⟩
  have f := A.feasible xs hx.1
  have count : (A.run xs).length = m := by
    rw [← List.length_map (f:=Prod.fst),f.1,len]
  obtain ⟨u,v⟩ := totals ht (A.run xs) (by
    intro e h
    have he' : e.1 ∈ xs := f.1 ▸ List.mem_map_of_mem (f:=Prod.fst) h
    exact ⟨f.2.1 _ h,data _ he',(hx.1.1 _ he').1⟩)
  rw [count] at u
  by_contra h
  have g : Guarantee A c B := by
    intro ys s hy hf
    exact le_of_not_gt (fun lt => h ⟨ys,s,hy.1,hy.2,hf,lt⟩)
  linarith only [combine ht seed u v hc g,big]

theorem refute : UnitSlackRefutation := by
  rintro m hm ⟨A,B,h⟩
  have h₁ : (576:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : 0 < (m:ℝ) := by linarith
  have h₃ : 0 ≤ 2 + 1/(m:ℝ) :=
    add_nonneg (by norm_num) (div_nonneg zero_le_one h₂.le)
  have h₄ : 2 + 1/(m:ℝ) < 1151/575 := by
    have fact : 1/(m:ℝ) < 1/575 := (div_lt_iff₀ h₂).mpr (by linarith)
    linarith
  obtain ⟨xs,s,hx,_,hf,lt⟩ := lower m hm A _ h₃ h₄ B
  exact (h xs s hx hf).not_gt lt

theorem resolution : Claim := ⟨lower, refute⟩

#print axioms AdmissionClaim.resolution

end AdmissionClaim
