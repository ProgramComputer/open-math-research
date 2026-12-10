import FourEval
import FourLags
namespace Four.Packed
open Ladder
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

theorem clen (k : ℕ) (hk : k=1 ∨ k=2) (i : Fin 105) :
    (coeff k i).length ≤ 2*k*(i.val+1)+1 := by
  revert i
  rcases hk with rfl|rfl <;> decide +kernel

def res (w k n : ℕ) : Bool :=
  let u := Y w
  let v := C 1
  equal w (det u v (n+105*k))
    (sumC 105 (fun i => hom u v (2*k*(i.val+1)) (coeff k i) * det u v (n+(104-i.val)*k)))

theorem res_ok {w k n : ℕ} {x : ℝ} {f : ℕ → ℝ} (hf : Rows x f)
    (hk : k=1 ∨ k=2) (h : res w k n) :
    D f (n+105*k) = ∑ i : Fin 105, ev x (coeff k i) * D f (n+(104-i.val)*k) := by
  have hu : Rep w x (Y w) (x*1) := by simpa using repY w x
  have hv : Rep w x (C 1) 1 := by simpa using repC w x 1
  have hd (j : ℕ) : Rep w x (det (Y w) (C 1) j) (D f j) := by
    simpa using repDet hu hv hf j
  refine (hd _).eq (repSum _ _ ?_) h
  intro i
  exact (show Rep w x (hom (Y w) (C 1) (2*k*(i.val+1)) (coeff k i)) (ev x (coeff k i)) from
    by simpa using repHom hu hv _ _ (clen k hk i)).mul (hd _)

def allOn (a len : ℕ) (pred : ℕ → Bool) := (List.range len).all (fun j => pred (a+j))
theorem allOn_ok {a len : ℕ} {pred : ℕ → Bool} (h : allOn a len pred) (n : ℕ)
    (lo : a ≤ n) (hi : n < a+len) : pred n := by
  have h' := List.all_eq_true.mp h (n-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using h'
end Four.Packed
