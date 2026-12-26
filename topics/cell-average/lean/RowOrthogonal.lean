import RowRootTest
import RowFinite

/-!
The useful inductive hypothesis is a sign test. A nonzero multiplier
of lower degree cannot make the polynomial nonnegative throughout
the interval. Dividing out an interior root preserves this test
because one can transfer the removed factor to the multiplier.
-/
noncomputable section
namespace CellAverage

variable {n k : ℕ} {f g : RowFn} {μ : ℕ → ℝ} {r : ℝ}

theorem RowDegree.vanish (hf : RowDegree n f) (v : ℕ → ℝ)
    (h : ∀ i ≤ n, v i = 0) : f v = 0 :=
  hf.rowX.vanish (fun i _ => v i) (fun i _ d => h i (by omega))

theorem Row.swap_apply (hf : Row f) (hg : Row g) (w : Table) :
    f (fun i => g (fun j => w i j)) = g (fun j => f (fun i => w i j)) := by
  induction hf with
  | zero => exact hg.zeros.symm
  | @step h a i _ ih =>
    dsimp only
    rw [hg.add (fun j => a * w i j) (fun j => h (fun l => w l j)),
      hg.scale _ (fun j => w i j),ih]

theorem Row.orthogonal (hf : Row f) (h : ∀ i < n, f (fun j => μ (j+i)) = 0)
    (hk : k < n) (hg : RowDegree k g) : rowMul f g μ = 0 := by
  rw [rowMul,hf.swap_apply hg.row (fun i j => μ (i+j))]
  exact hg.vanish _ (fun i hi => h i (hi.trans_lt hk))

def RowSignTest (n : ℕ) (f : RowFn) : Prop :=
  ∀ k < n, ∀ g, RowDegree k g → g ≠ 0 → ∃ x, |x| ≤ 1 ∧ rowVal f x * rowVal g x < 0

theorem RowDegree.sign_test (hf : RowDegree n f) (hne : f ≠ 0)
    (hpos : RowPositive (2*n-1) μ) (horth : ∀ i < n, f (fun j => μ (j+i)) = 0) :
    RowSignTest n f := by
  intro k hk g hg ng
  by_contra! h
  have pos := hpos _ ((hf.mul hg).mono (by omega)) (hf.mul_ne_zero hg hne ng)
    (fun x hx => by rw [hf.evalMul hg]; exact h x hx)
  exact pos.ne' (hf.row.orthogonal horth hk hg)

theorem RowSignTest.div (ht : RowSignTest (n+1) f) (hf : Row f) (hr : rowVal f r = 0) :
    RowSignTest n (rowDiv r f) := by
  intro k hk g hg ng
  obtain ⟨x,hx,h⟩ := ht (k+1) (by omega) _ (hg.linear r) (rowLinear_ne_zero ng r)
  have d := hf.evalDiv r x
  rw [hr,sub_zero] at d
  rw [hg.row.evalLinear,← d,mul_mul_mul_comm] at h
  exact ⟨x,hx,lt_of_not_ge fun bad => h.not_ge (mul_nonneg (mul_self_nonneg _) bad)⟩

/-- A repeated root would make the quotient by the square of its
linear factor a forbidden multiplier. -/
theorem RowSignTest.simple (ht : RowSignTest (n+1) f)
    (hf : RowDegree (n+1) f) (hne : f ≠ 0) (hr : rowVal f r = 0) :
    rowVal (rowDiv r f) r ≠ 0 := by
  have hq : RowDegree n (rowDiv r f) := hf.div r
  have nq := hf.row.div_ne_zero hne hr
  by_cases e : n = 0
  · subst n
    exact hq.no_zero nq _
  intro z
  obtain ⟨x,_,h⟩ := ht (n-1) (by omega) _ (hq.div r) (hq.row.div_ne_zero nq z)
  have d := hf.row.evalDiv r x
  rw [hr,sub_zero] at d
  have t := hq.row.evalDiv r x
  rw [z,sub_zero] at t
  rw [← d,mul_right_comm, t] at h
  exact h.not_ge (mul_self_nonneg _)

end CellAverage
