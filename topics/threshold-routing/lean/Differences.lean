import Box

noncomputable section
namespace Routing.System
variable {M : System} {D g : ℝ} {v : Table}

/-- Expected losses caused by occupying one more server. -/
def A (v : Table) (i j : ℕ) := v i j - v (i+1) j
def B (v : Table) (i j : ℕ) := v i j - v i (j+1)
def G (v : Table) (i j : ℕ) := v i (j+1) - v (i+1) j

/-- Departure terms after taking a first difference. -/
def lhs (M : System) (D : ℝ) (f : Table) (i j : ℕ) : ℝ :=
  (1+D+M.h+M.l+i+j)*f i j - i * f (i-1) j - j * f i (j-1)

private theorem down (j : ℕ) (f : ℕ → ℝ) :
    (j:ℝ)*f (j-1+1) = j*f j := by
  cases j with
  | zero => simp
  | succ j => rfl

theorem vertical (e : M.Bellman D g v) {i j : ℕ} (hi : i ≤ M.a) (hj : j < M.b) :
    M.lhs D (B v) i j = M.h * B (M.high v) i j + M.l * B (M.forced v) i j := by
  have h := e i j ⟨hi,hj.le⟩
  have k := e i (j+1) ⟨hi,hj⟩
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at k
  unfold lhs B
  linarith only [h,k,down j (v i)]

theorem horizontal (e : M.Bellman D g v) {i j : ℕ} (hi : i < M.a) (hj : j ≤ M.b) :
    M.lhs D (A v) i j = M.h * A (M.high v) i j + M.l * A (M.forced v) i j := by
  have h := e i j ⟨hi.le,hj⟩
  have k := e (i+1) j ⟨hi,hj⟩
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at k
  unfold lhs A
  linarith only [h,k,down i (fun k => v k j)]

theorem diagonal (e : M.Bellman D g v) {i j : ℕ} (hi : i < M.a) (hj : j < M.b) :
    M.lhs D (G v) i j = M.h * G (M.high v) i j + M.l * G (M.forced v) i j := by
  have p := horizontal e hi hj.le
  have q := vertical e hi.le hj
  unfold lhs G
  unfold lhs A at p
  unfold lhs B at q
  linarith only [p,q]

end Routing.System
end
