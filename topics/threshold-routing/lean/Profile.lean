import Box

noncomputable section
namespace Routing.System
variable (M : System) (D : ℝ)

/-- Build the vertical reference values and their backward increments
starting at the full B boundary. -/
def pair : ℕ → ℝ × ℝ
  | 0 => (M.r, 0)
  | n+1 =>
    let p := pair n
    let c := ((1+D)*p.1 + M.l*p.2) / ((M.b-n : ℕ) : ℝ)
    (p.1 + c, c)

def T (j : ℕ) := (M.pair D (M.b-j)).1
def inc (j : ℕ) := (M.pair D (M.b-j)).2
def remn (j : ℕ) := (1+D) * M.T D j + M.l * M.inc D j - j * M.inc D (j-1)

theorem T_last : M.T D M.b = M.r := by simp [T, pair]
theorem inc_last : M.inc D M.b = 0 := by simp [inc, pair]

variable {M D}

theorem profile_step (D : ℝ) {j} (hj : j < M.b) :
    M.T D j = M.T D (j+1) + M.inc D j ∧
    ((j:ℝ)+1)*M.inc D j = (1+D)*M.T D (j+1) + M.l * M.inc D (j+1) := by
  have e : M.b-j = (M.b-(j+1))+1 := by omega
  have f : M.b-(M.b-(j+1)) = j+1 := by omega
  unfold T inc
  rw [e, pair]
  dsimp only
  rw [f, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by linarith only [Nat.cast_nonneg (α := ℝ) j])]
  exact ⟨rfl,rfl⟩

theorem profile_nonneg (hD : 0 ≤ D) (j) (hj : j ≤ M.b) :
    0 ≤ M.T D j ∧ 0 ≤ M.inc D j ∧ (j < M.b → M.inc D (j+1) ≤ M.inc D j) := by
  rcases hj.eq_or_lt with e | e
  · rw [e, T_last, inc_last]
    exact ⟨M.q0.trans M.qr.le, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨p,q,h⟩ := profile_nonneg hD (j+1) e
  obtain ⟨a,b⟩ := profile_step D e
  have c := add_nonneg zero_le_one hD
  have n : (0:ℝ) < j+1 := by linarith only [Nat.cast_nonneg (α := ℝ) j]
  have nd : 0 ≤ M.inc D j := by
    apply nonneg_of_mul_nonneg_right _ n
    rw [b]
    exact add_nonneg (mul_nonneg c p) (mul_nonneg M.l0 q)
  refine ⟨le_trans ?_ a.ge, nd, fun _ => ?_⟩
  · exact add_nonneg p nd
  rcases (show j+1 ≤ M.b from e).eq_or_lt with f | f
  · rw [f, inc_last]
    exact nd
  obtain ⟨a',b'⟩ := profile_step D f
  rw [Nat.cast_add, Nat.cast_one] at b'
  apply le_of_mul_le_mul_left _ n
  linarith only [b, b', q, mul_le_mul_of_nonneg_left
    (show M.T D (j+1+1) ≤ M.T D (j+1) by linarith only [a',q]) c,
    mul_le_mul_of_nonneg_left (h f) M.l0]
termination_by M.b - j

theorem remn_eq (D : ℝ) {j : ℕ} (hj : j ≤ M.b) (hp : 0 < j) : M.remn D j = 0 := by
  cases j with
  | zero => exact absurd hp (lt_irrefl _)
  | succ j =>
    unfold remn
    rw [Nat.succ_sub_one, Nat.cast_succ, (profile_step D (j := j) hj).2, sub_self]

theorem remn_nn (hD : 0 ≤ D) {j} (hj : j ≤ M.b) : 0 ≤ M.remn D j := by
  by_cases h : 0 < j
  · rw [remn_eq D hj h]
  rw [show j = 0 by omega]
  unfold remn
  rw [Nat.cast_zero, zero_mul, sub_zero]
  obtain ⟨u,v,_⟩ := profile_nonneg (M := M) hD 0 (Nat.zero_le _)
  exact add_nonneg (mul_nonneg (add_nonneg zero_le_one hD) u) (mul_nonneg M.l0 v)

theorem inc_dec (hD : 0 ≤ D) {j k} (hjk : j ≤ k) (hk : k ≤ M.b) :
    M.inc D k ≤ M.inc D j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h : n < M.b := hk
    exact ((profile_nonneg hD n h.le).2.2 h).trans (ih h.le)

end Routing.System
end
