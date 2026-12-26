import AuxAnn
import RowTrace

noncomputable section
namespace CellAverage

theorem initial_aux {n : ℕ} {c : ℝ} {f : RowFn} (e : c*capacity n = 1)
    (h : rowXPoly f = rowXPoly (fun w => (1/capacity n)*legD n w)) :
    ∃ v : RowFn, aux n c 0 0 = rowAux f (legendre (n+1)) v ∧ RowDegree 1 v := by
  unfold aux
  split
  · have eq : tilted n c = f := by
      have hc : c = 1/capacity n := (eq_div_iff (capacity_pos n).ne').mpr e
      funext w
      have a : f w = (1/capacity n)*legD n w := congrFun h (fun i _ => w i)
      unfold tilted
      rw [e,sub_self,zero_mul,zero_add,a,hc]
    refine ⟨fun w => (-1) * w 1,?_,(row_atom le_rfl).times _⟩
    funext w
    unfold evenAux
    rw [eq,tilted_zero]
    simp only [rowAux,product,rowXPoly,rowYPoly,tensorRow,rowVar,add_zero,zero_add,sub_zero,
      one_mul,zero_mul]
    have hf : Row f := by
      rw [← eq]
      exact (tilted_degree n c).row
    rw [hf.scale]
    ring
  · refine ⟨0,?_,Degree.zero⟩
    have hf : Row f := by
      have eq : f = fun w => (1/capacity n)*legD n w := by
        funext w
        exact congrFun h (fun i _ => w i)
      rw [eq]
      exact ((der_degree n).times _).row
    funext w
    simp [oddAux,tilted_zero,rowAux,product,rowXPoly,rowYPoly,hf.zeros]

end CellAverage
