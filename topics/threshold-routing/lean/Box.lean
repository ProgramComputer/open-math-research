import RoutingClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Routing

theorem line_max (n : ℕ) (f : ℕ → ℝ) : ∃ i ≤ n, ∀ j ≤ n, f j ≤ f i := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro j hj
    have : j = 0 := by omega
    rw [this]
  | succ n ih =>
    obtain ⟨i, hi, hf⟩ := ih
    rcases le_total (f i) (f (n+1)) with h | h
    · refine ⟨n+1, le_rfl, ?_⟩
      intro j hj
      by_cases e : j = n+1
      · rw [e]
      exact (hf j (by omega)).trans h
    refine ⟨i, Nat.le.step hi, ?_⟩
    intro j hj
    by_cases e : j = n+1
    · rw [e]
      exact h
    exact hf j (by omega)

theorem box_max (a b : ℕ) (f : Table) :
    ∃ i ≤ a, ∃ j ≤ b, ∀ k ≤ a, ∀ m ≤ b, f k m ≤ f i j := by
  choose t ht hm using (fun i => line_max b (f i))
  obtain ⟨x, hx, h⟩ := line_max a (fun i => f i (t i))
  exact ⟨x, hx, t x, ht x, fun k hk m hmb => (hm k m hmb).trans (h k hk)⟩

namespace System
variable (M : System)

theorem pos : 0 < M.rate := M.active

theorem largest (f : Table) :
    ∃ i j, M.valid i j ∧ ∀ k m, M.valid k m → f k m ≤ f i j := by
  obtain ⟨x, hx, y, hy, h⟩ := box_max M.a M.b f
  exact ⟨x, y, ⟨hx,hy⟩, fun k m hkm => h k hkm.1 m hkm.2⟩

theorem bounded (f : Table) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i j, M.valid i j → -B ≤ f i j ∧ f i j ≤ B := by
  obtain ⟨x,y,_,h⟩ := M.largest (fun i j => |f i j|)
  exact ⟨|f x y|, abs_nonneg _, fun i j hij => abs_le.mp (h i j hij)⟩

/-- Temporarily force acceptance when B has spare capacity. -/
def forced (v : Table) (i j : ℕ) :=
  if j < M.b then M.r + v i (j+1)
  else if i < M.a then max (v i j) (M.r + v (i+1) j)
  else v i j

def rhs (v : Table) (i j : ℕ) :=
  M.h * M.high v i j + M.l * M.forced v i j +
    i * v (i-1) j + j * v i (j-1)

def coeff (D : ℝ) (i j : ℕ) : ℝ := D + M.h + M.l + i + j

def drift (D : ℝ) (v : Table) (i j : ℕ) :=
  M.rhs v i j - M.coeff D i j * v i j

def Bellman (D g : ℝ) (v : Table) : Prop :=
  ∀ i j, M.valid i j →
    g + (D + M.h + M.l + i + j) * v i j =
      M.h * M.high v i j + M.l * M.forced v i j +
        i * v (i-1) j + j * v i (j-1)

theorem valid.decrA {M : System} {i j} (h : M.valid i j) : M.valid (i-1) j :=
  ⟨(Nat.sub_le _ _).trans h.1, h.2⟩

theorem valid.decrB {M : System} {i j} (h : M.valid i j) : M.valid i (j-1) :=
  ⟨h.1, (Nat.sub_le _ _).trans h.2⟩

end System
end Routing
end
