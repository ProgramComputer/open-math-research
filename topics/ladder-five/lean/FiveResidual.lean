import FiveEval
import FiveLags
namespace Five.Packed
open Ladder
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

theorem clen (k : ℕ) (hk : k=1 ∨ k=2) (i : Fin 210) :
    (coeff k i).length ≤ 2*k*(i.val+1)+1 := by
  revert i
  rcases hk with rfl|rfl <;> decide +kernel

def direct (w : ℕ) (p : Co) : Code := ⟨enc ↑w p, mass p⟩

theorem repDirect (w : ℕ) (x : ℝ) (p : Co) : Rep w x (direct w p) (ev x p) :=
  ⟨p, rfl, le_rfl, rfl⟩

/-- Accumulate over natural-number indices, avoiding repeated embeddings of Fin. -/
def sumN (f : ℕ → Code) : ℕ → Code
  | 0 => C 0
  | n+1 => sumN f n + f n

theorem repSumN {w : ℕ} {x : ℝ} (n : ℕ) (f : ℕ → Code) (g : ℕ → ℝ)
    (h : ∀ i, Rep w x (f i) (g i)) :
    Rep w x (sumN f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa [sumN] using repC w x 0
  | succ n ih =>
    rw [sumN, Finset.sum_range_succ]
    exact ih.add (h n)

def term (w k n i : ℕ) : Code :=
  if h : i < 210 then direct w (coeff k ⟨i,h⟩) * det (Y w) (C 1) (n+(209-i)*k)
  else C 0

def res (w k n : ℕ) : Bool :=
  equal w (det (Y (oddBase w)) (C 1) (n+210*k)) (sumN (term (oddBase w) k n) 210)

theorem res_ok {w k n : ℕ} {x : ℝ} {f : ℕ → ℝ} (hf : Rows x f)
    (_hk : k=1 ∨ k=2) (h : res w k n) :
    D f (n+210*k) = ∑ i : Fin 210, ev x (coeff k i) * D f (n+(209-i.val)*k) := by
  have hu : Rep (oddBase w) x (Y (oddBase w)) (x*1) := by simpa using repY (oddBase w) x
  have hv : Rep (oddBase w) x (C 1) 1 := by simpa using repC (oddBase w) x 1
  have hd (j : ℕ) : Rep (oddBase w) x (det (Y (oddBase w)) (C 1) j) (D f j) := by
    simpa using repDet hu hv hf j
  let g (i : ℕ) : ℝ := if hi : i < 210 then ev x (coeff k ⟨i,hi⟩) * D f (n+(209-i)*k) else 0
  have e : (∑ i ∈ Finset.range 210, g i) = ∑ i : Fin 210, ev x (coeff k i) * D f (n+(209-i.val)*k) := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [g,i.isLt]
  rw [← e]
  refine (hd _).eq (repSumN 210 (term (oddBase w) k n) g ?_) h
  intro i
  unfold term g
  split
  · exact (repDirect _ _ _).mul (hd _)
  · simpa using repC (oddBase w) x 0

def allOn (a len : ℕ) (pred : ℕ → Bool) := (List.range len).all (fun j => pred (a+j))
theorem allOn_ok {a len : ℕ} {pred : ℕ → Bool} (h : allOn a len pred) (n : ℕ)
    (lo : a ≤ n) (hi : n < a+len) : pred n := by
  have h' := List.all_eq_true.mp h (n-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using h'
end Five.Packed
