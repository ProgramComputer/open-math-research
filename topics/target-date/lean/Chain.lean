import Offline

namespace TargetDate

variable {s u : State} {a b δ d t m : ℕ} {r : ℝ}

noncomputable def small : ℕ → ℝ
  | 0 => 1
  | n+1 => small n/4

theorem size_bound (n : ℕ) : 0 < small n ∧ small n ≤ 1 := by
  induction n with
  | zero => norm_num [small]
  | succ n ih => rw [small];constructor <;> linarith [ih.1,ih.2]

/-- At the start of each new triple the offset goes down by two,
and the residual size parameter is multiplied by four. -/
theorem chain (n : ℕ) {e p : ℕ} (span : 2*n < δ) (time : t ≤ a)
    (base : n = 0 → e = 0) (hp : Front s a δ (small n))
    (ho : Carry u (a+2*n) (small n) e) (kp : Sparse s p) (ko : Sparse u m) :
    ∃ qs v w, Input qs t ∧ Assign δ true qs s v ∧ Assign δ false qs u w ∧
      Sparse v (p+2*n) ∧ Sparse w (m+e+n) := by
  induction n generalizing t a e s u p m with
  | zero =>
    rw [base rfl]
    exact ⟨[],s,u,trivial,.nil _,.nil _,by simpa using kp,by simpa using ko⟩
  | succ n ih =>
    let b := a+2*(n+1)
    let r := small (n+1)
    have h : Bounds a b δ r :=
      ⟨by unfold b;omega,by unfold b;omega,(size_bound _).1,by
        unfold r; rw [small]; linarith [(size_bound n).2]⟩
    have r' : 4*r = small n := by unfold r;rw [small];ring
    obtain ⟨vp,hp'⟩ := nextP h hp kp
    obtain ⟨vo,ho'⟩ := nextO h ho ko
    rw [r'] at hp'
    rw [r',show b+δ-2 = a+δ+2*n by unfold b;omega] at ho'
    obtain ⟨qs,v,w,k,j,o,p',m'⟩ :=
      ih (by omega) (Nat.succ_le_of_lt h.span) (fun _ => rfl) hp' ho' vp vo
    exact ⟨triple a b r ++ qs,v,w,valid_input h time k,datesP h hp j,datesO h o,
      by rw [show p+2*(n+1) = p+2+2*n by omega];exact p',
      by rw [show m+e+(n+1) = m+e+1+0+n by omega];exact m'⟩

end TargetDate
