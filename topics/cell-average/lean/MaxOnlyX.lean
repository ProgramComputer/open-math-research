import MaxSlices
import MaxEndTest
import Dominates

/-!
Every slice has the same leading x coefficient by total degree.
Hence any difference of slices has lower degree. The one-variable
kernel contains no nonzero polynomial of lower degree.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {p : Poly} {a : ℝ}

theorem rowAt_top (d : Degree n p) (s t : ℝ) :
    rowAt p s (entry n) = rowAt p t (entry n) := by
  unfold rowAt sliceX
  rw [← sub_eq_zero,← d.sub]
  apply d.vanish
  intro i j ij
  by_cases h : i = n
  · simp only [show j = 0 by omega,pow_zero,sub_self]
  simp [entry,h]

theorem side_equal_slices (hn : 0 < n) (da : 0 ≤ a) (cap : 2*a*capacity n ≤ 1)
    (d : Degree n p) (z : residual 1 a (square p) = 0) (s t : ℝ) :
    rowAt p s = rowAt p t := by
  let f := rowAt p s
  let g := rowAt p t
  let r : RowFn := fun w => f w + (-1)*g w
  have df : RowDegree n f := d.rowAt s
  have dg : RowDegree n g := d.rowAt t
  have dr : RowDegree n r := df.sum (dg.times (-1))
  have psd := side_psd hn da cap
  have zs := side_zero_slices hn da cap d z s
  have zt := side_zero_slices hn da cap d z t
  have van : residual 1 a (square (rowXPoly r)) = 0 := by
    change residual 1 a (square (fun w => rowXPoly f w + (-1)*rowXPoly g w)) = 0
    have az := dg.rowX.annihilate psd zt _ df.rowX
    rw [df.rowX.residual_variation dg.rowX,az]
    change residual 1 a (square (rowXPoly (rowAt p s))) + _ +
      _ * residual 1 a (square (rowXPoly (rowAt p t))) = 0
    rw [zs,zt]
    ring
  have e : r = 0 := by
    by_contra ne
    apply dr.max_lead hn ne van psd
    change rowAt p s (entry n) + (-1)*rowAt p t (entry n) = 0
    rw [rowAt_top d s t]
    ring
  funext w
  have h : rowAt p s w + (-1)*rowAt p t w = 0 := congrFun e w
  linarith only [h]

theorem side_only_x (hn : 0 < n) (da : 0 ≤ a) (cap : 2*a*capacity n ≤ 1)
    (d : Degree n p) (z : residual 1 a (square p) = 0) :
    p = rowXPoly (rowAt p 0) := by
  let g := rowXPoly (rowAt p 0)
  let r : Poly := fun w => p w + (-1)*g w
  have dr : Degree n r := d.plus ((d.rowAt 0).rowX.constMul (-1))
  have e : r = 0 := by
    by_contra ne
    obtain ⟨x,y,hxy⟩ := nonvanishing dr.half_twice (dr.area_strict ne)
    apply hxy
    change val p x y + (-1)*val (rowXPoly (rowAt p 0)) x y = 0
    rw [rowX_val,side_equal_slices hn da cap d z 0 y]
    change val p x y + (-1)*val p x y = 0
    ring
  funext w
  have h : p w + (-1)*rowXPoly (rowAt p 0) w = 0 := congrFun e w
  linarith only [h]

theorem end_nonzero (hn : 0 < n) (da : 0 ≤ a) (cap : 2*a*capacity n ≤ 1)
    (d : Degree n p) (ne : p ≠ 0) (z : residual 1 a (square p) = 0) :
    val p 1 1 ≠ 0 ∧ ∃ f, p = rowXPoly f ∧ RowDegree n f ∧ f (entry n) ≠ 0 ∧
      ∃ x, RowRoots n f x := by
  let f := rowAt p 0
  have hf : RowDegree n f := d.rowAt 0
  have eq : p = rowXPoly f := side_only_x hn da cap d z
  have nf : f ≠ 0 := by
    intro h
    exact ne (by rw [eq,h]; rfl)
  rw [eq] at z ⊢
  have psd := side_psd hn da cap
  have lead := hf.max_lead hn nf z psd
  have ann := hf.side_ann (hf.rowX.annihilate psd z)
  obtain ⟨x,hx⟩ := hf.lobatto_roots nf (hf.row.lobatto_orthogonal (hf.side_extra lead ann))
  refine ⟨?_,f,rfl,hf,lead,x,hx⟩
  rw [rowX_val]
  intro h
  obtain ⟨i,hi,e⟩ := hx.complete _ h
  have lt := hx.inside i hi
  rw [e,abs_one] at lt
  exact (lt_irrefl _) lt

theorem via_square_end : SquareEndTest := by
  intro n hn q h
  have cap := trial_bound n (h.psd _ (der_degree n).rowX)
  apply end_nonzero hn h.rate_pos.le _ h.degree h.nonzero h.zero
  linarith only [cap]

theorem via_block_end : BlockEndTest := by
  intro n hn q h
  have cap := block_bound n zero_lt_one le_rfl
  obtain ⟨nz,f,eq,df,lead,_⟩ := end_nonzero hn (blockRate_lower n zero_lt_one le_rfl)
    (by linarith only [cap]) h.degree h.nonzero h.zero
  exact ⟨nz,f,eq,df,lead⟩

end CellAverage
