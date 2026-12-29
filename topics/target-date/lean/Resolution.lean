import Chain

namespace TargetDate

theorem family (n : ℕ) (h : 0 < n) :
    ∃ qs s u, Input qs 0 ∧ Assign (2*n+1) true qs (fun _ => []) s ∧
    Assign (2*n+1) false qs (fun _ => []) u ∧ Cost s (2*n) ∧ Cost u (n+1) := by
  have hp : Front (fun _ => []) 0 (2*n+1) (small n) := by simp [Front]
  have ho : Carry (fun _ => []) (0+2*n) (small n) 1 := by
    simp [Carry]
    exact div_nonneg (size_bound n).1.le (by norm_num)
  obtain ⟨qs,v,w,i,j,k,l,m⟩ :=
    chain n (Nat.lt_succ_self _) (le_refl 0) (by omega) hp ho init init
  exact ⟨qs,v,w,i,j,k,by simpa using l.cost,by simpa [Nat.add_comm] using m.cost⟩

theorem resolution : Claim := by
  intro c hc h
  have pos : 0 < 2-c := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(2-c))
  have e : 0 < (n : ℝ) := (div_nonneg hc pos.le).trans_lt hn
  obtain ⟨qs,s,u,i,j,k,l,m⟩ := family n (by exact_mod_cast e)
  refine ⟨2*n+1,qs,s,u,2*n,n+1,by omega,i,j,k,l,m,by omega,?_⟩
  push_cast
  linarith [(div_lt_iff₀ pos).mp hn]

#print axioms TargetDate.resolution

end TargetDate
