import NodeDet

/-! Keep track of the combined degree in the node (s,r) and
evaluation variables (x,y) in the divided-difference determinant. -/
noncomputable section
namespace CellAverage
open Finset

inductive Joint (k : ℕ) : (ℝ → ℝ → Poly) → Prop
  | zero : Joint k (fun _ _ _ => 0)
  | term (a b i j : ℕ) (d : a+b+i+j ≤ k) :
      Joint k (fun s r w => s^a*r^b*w i j)
  | plus {f g} (hf : Joint k f) (hg : Joint k g) :
      Joint k (fun s r w => f s r w + g s r w)
  | times {f} (c : ℝ) (hf : Joint k f) :
      Joint k (fun s r w => c * f s r w)

variable {k l : ℕ} {f g : ℝ → ℝ → Poly}

theorem Joint.mono (h : Joint k f) (e : k ≤ l) : Joint l f := by
  induction h with
  | zero => exact .zero
  | term a b i j d => exact .term a b i j (d.trans e)
  | plus _ _ a b => exact .plus a b
  | times c _ a => exact .times c a

theorem Joint.shift (h : Joint k f) (a b i j : ℕ) (d : a+b+i+j+k ≤ l) :
    Joint l (fun s r w => s^a*r^b*f s r (fun u v => w (i+u) (j+v))) := by
  induction h with
  | zero => simp only [mul_zero]; exact .zero
  | term e z x y m =>
    have eq : (fun s r (w : Table) => (s:ℝ)^a*(r:ℝ)^b*(s^e*r^z*w (i+x) (j+y))) =
        (fun s r w => s^(a+e)*r^(b+z)*w (i+x) (j+y)) := by
      funext s r w
      rw [pow_add,pow_add]
      ring
    rw [eq]
    exact .term _ _ _ _ (by omega)
  | plus _ _ m n =>
    simp only [mul_add]
    exact .plus m n
  | times c _ m =>
    simp only [mul_left_comm _ c]
    exact .times c m

theorem Joint.prod (h : Joint k f) (e : Joint l g) :
    Joint (k+l) (fun s r => product (f s r) (g s r)) := by
  unfold product
  induction h with
  | zero => exact .zero
  | term a b i j d => exact e.shift a b i j (by omega)
  | plus _ _ m n => exact .plus m n
  | times c _ m => exact .times c m

theorem difference_x (i j a : ℕ) (d : a+i+j ≤ k+1) :
    Joint k (fun s _ w => s^a * difference s (fun h => w h j) i) := by
  induction i generalizing a with
  | zero => simp only [difference,mul_zero]; exact .zero
  | succ i ih =>
    simp only [difference,mul_add,← mul_assoc,← pow_succ]
    apply Joint.plus
    · simpa using (Joint.term (k:=k) a 0 i j (by omega))
    exact ih (a+1) (by omega)

theorem difference_y (i j b : ℕ) (d : b+i+j ≤ k+1) :
    Joint k (fun s r w => s^i * r^b * difference r (fun h => w 0 h) j) := by
  induction j generalizing b with
  | zero => simp only [difference,mul_zero]; exact .zero
  | succ j ih =>
    have h (s r t : ℝ) : s^i*r^b*(r*t) = s^i*r^(b+1)*t := by
      rw [pow_succ]
      ring
    simp only [difference,mul_add,h]
    exact .plus (.term i b 0 j (by omega)) (ih (b+1) (by omega))


variable {p q : Poly}

theorem Degree.Jdx (d : Degree k p) :
    Joint (k-1) (fun s _ => CellAverage.dx s p) := by
  unfold CellAverage.dx
  induction d with
  | zero => exact .zero
  | step i j c h _ ih =>
    apply Joint.plus _ ih
    apply Joint.times
    simpa only [pow_zero,one_mul] using difference_x (k:=k-1) i j 0 (by omega)

theorem Degree.Jdy (d : Degree k p) :
    Joint (k-1) (fun s r => CellAverage.dy s r p) := by
  unfold CellAverage.dy
  induction d with
  | zero => exact .zero
  | step i j c h _ ih =>
    apply Joint.plus _ ih
    apply Joint.times
    simpa only [pow_zero,mul_one] using difference_y (k:=k-1) i j 0 (by omega)

theorem joint_det (d : Degree k p) (e : Degree (k+1) q) (hk : 0 < k) :
    Joint (2*k-1) (detPoly p q) := by
  have m := (d.Jdx.prod e.Jdy).mono (show k-1+(k+1-1) ≤ 2*k-1 by omega)
  have n := (e.Jdx.prod d.Jdy).mono (show k+1-1+(k-1) ≤ 2*k-1 by omega)
  unfold detPoly
  simpa only [neg_one_mul,sub_eq_add_neg] using m.plus (n.times (-1))

end CellAverage
