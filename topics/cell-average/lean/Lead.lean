import NodeTest
import Constraints

noncomputable section
namespace CellAverage
open Finset

def level (n : ℕ) (z : Index ⊕ Index) :=
  Sum.elim (fun x : Index => n + (x.1+x.2)) (fun x : Index => n+1+(x.1+x.2)) z

def position : Index ⊕ Index → ℕ ⊕ ℕ := Sum.map Sigma.fst Sigma.fst
variable {n : ℕ} {p q b : Poly}

theorem position_mem (hn : 0 < n) {z : Index ⊕ Index} (hz : z ∈ constraints n) :
    position z ∈ positions n := by
  rcases mem_disjSum.mp hz with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · have := (mem_basis _ _).mp hx
    exact mem_disjSum.mpr (.inl ⟨_,mem_range.mpr (show x.1 < n+1 by omega),rfl⟩)
  have := (mem_basis _ _).mp hx
  exact mem_disjSum.mpr (.inr ⟨_,mem_range.mpr (show x.1 < n by omega),rfl⟩)


theorem level_inj {z u : Index ⊕ Index} (h : level n z = level n u)
    (g : position z = position u) : z = u := by
  rcases z with ⟨i,j⟩|⟨i,j⟩ <;> rcases u with ⟨a,c⟩|⟨a,c⟩ <;>
    simp [level,position] at g h ⊢ <;> omega

theorem row_level (dq : Degree n q) (db : Degree (n+1) b) (z : Index ⊕ Index) :
    Degree (level n z) (rows q b z) := by
  cases z with
  | inl x => exact dq.shiftBy x
  | inr x => exact db.shiftBy x

theorem scan_eval (k : ℕ) (x : Index) (v : ℕ → ℝ) :
    shiftBy p x (scan (k+(x.1+x.2)) v) = shiftTop p k x.1 v := by
  unfold shiftBy shiftTop scan
  congr 1
  funext i j
  split <;> split <;> first | rfl | omega

theorem scan_level (n : ℕ) (z : Index ⊕ Index) (v : ℕ → ℝ) :
    rows q b z (scan (level n z) v) = topRows q b n (position z) v := by
  cases z with
  | inl x => exact scan_eval _ _ _
  | inr x => exact scan_eval _ _ _

end CellAverage
