import CauchyRows

noncomputable section
namespace CellAverage

theorem moment_shift (i d s : ℕ) :
    moment (i+(2*s+d)) = endPt (i+d) / (i+off d s) := by
  have e : (i+(2*s+d)) % 2 = (i+d)%2 := by omega
  unfold moment off endPt
  rw [e]
  push_cast
  ring

theorem Row.from_moments {f : RowFn} (hf : Row f)
    (h : ∀ a, f (fun i => moment (i+a)) = 0) (w : ℕ → ℝ) : f w = 0 := by
  have v (d : ℕ) := hf.recover (fun i => endPt (i+d)) d 0 (by
    intro s _
    simp_rw [← moment_shift]
    apply h) w
  have a := hf.add (fun i => endPt (i+0)*w i) (fun i => endPt (i+1)*w i)
  have e (i : ℕ) : endPt (i+0)*w i + endPt (i+1)*w i = w i := by
    unfold endPt
    split_ifs <;> first | omega | ring
  simp_rw [e] at a
  exact a.trans (by rw [v 0, v 1, add_zero])

variable {k : ℕ} {p : Poly}

theorem Degree.rowX (hp : Degree k p) (u : ℕ → ℝ) :
    Row (fun w => p (fun i j => w i * u j)) := by
  induction hp with
  | zero => exact Row.zero
  | step i j a _ _ ih =>
    have e (x : ℝ) : a * (x * u j) = a * u j * x := by ring
    simp only [e]
    exact ih.step (a * u j) i

theorem Degree.rowY (hp : Degree k p) (u : ℕ → ℝ) :
    Row (fun w => p (fun i j => u i * w j)) := by
  induction hp with
  | zero => exact Row.zero
  | step i j a _ _ ih =>
    simp only [← mul_assoc a (u i)]
    exact ih.step (a * u i) j

theorem Degree.separate (hp : Degree k p)
    (h : ∀ a b, p (fun i j => moment (i+a)*moment (j+b)) = 0) (u v : ℕ → ℝ) :
    p (fun i j => u i * v j) = 0 := by
  apply (hp.rowY u).from_moments _ v
  intro b
  exact (hp.rowX (fun j => moment (j+b))).from_moments (fun a => h a b) u

end CellAverage
