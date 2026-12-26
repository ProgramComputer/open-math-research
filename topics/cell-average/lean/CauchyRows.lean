import CellPoly

/-! Recovering coefficients from all moment shifts without an inverse
matrix. Two shifts eliminate one pole of the Cauchy kernel. -/
noncomputable section
namespace CellAverage

abbrev RowFn := (ℕ → ℝ) → ℝ
inductive Row : RowFn → Prop where
  | zero : Row (fun _ => 0)
  | step {f : RowFn} (a : ℝ) (i : ℕ) (hf : Row f) :
      Row (fun w => a * w i + f w)

variable {f : RowFn}

theorem Row.scale (hf : Row f) (c : ℝ) (w : ℕ → ℝ) :
    f (fun i => c * w i) = c * f w := by
  induction hf with
  | zero => exact (mul_zero c).symm
  | step a i _ ih => dsimp only; rw [ih];ring

theorem Row.add (hf : Row f) (w v : ℕ → ℝ) :
    f (fun i => w i + v i) = f w + f v := by
  induction hf with
  | zero => exact (add_zero _).symm
  | step a i _ ih => dsimp only;rw [ih];ring

theorem Row.sub (hf : Row f) (w v : ℕ → ℝ) :
    f (fun i => w i - v i) = f w - f v := by
  induction hf with
  | zero => exact (sub_zero _).symm
  | step a i _ ih => dsimp only;rw [ih];ring

def off (d s : ℕ) := (2:ℝ) * s + d + 1
theorem off_pos (d s : ℕ) : 0 < off d s := by unfold off; positivity

theorem pivot (i j : ℕ) (a : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u < v) :
    (a * ((j:ℝ)-i) / (j+u)) / (j+v) =
      (v-u)⁻¹ * (((i:ℝ)+v) * (a/(j+v)) - (i+u) * (a/(j+u))) := by
  have : 0 < v-u := sub_pos.mpr h
  field_simp
  ring

theorem Row.recover (hf : Row f) (a : ℕ → ℝ) (d r : ℕ)
    (h : ∀ s ≥ r, f (fun i => a i / (i + off d s)) = 0) (w : ℕ → ℝ) :
    f (fun i => a i * w i) = 0 := by
  induction hf generalizing a r w with
  | zero => rfl
  | @step f c i hf ih =>
    let g : RowFn := fun w => c * w i + f w
    have hg : Row g := hf.step c i
    let u := off d r
    have hu : 0 < u := off_pos _ _
    let b : ℕ → ℝ := fun j => a j * ((j:ℝ)-i) / (j+u)
    have bi : b i = 0 := by simp [b]
    change ∀ s ≥ r, g (fun i => a i / (i + off d s)) = 0 at h
    have hb (s : ℕ) (hs : s ≥ r+1) : f (fun j => b j / (j + off d s)) = 0 := by
      have e : u < off d s := by
        have lt : (r:ℝ) < s := by exact_mod_cast Nat.lt_of_succ_le hs
        unfold u off
        linarith
      suffices g (fun j => b j / (j + off d s)) = 0 by
        simpa only [g,bi,zero_div,mul_zero,zero_add] using this
      have aux (j : ℕ) := pivot i j (a j) hu (off_pos d s) e
      unfold b
      simp_rw [aux]
      rw [hg.scale _ (fun j => (i+off d s)*(a j/(j+off d s)) -
        (i+u)*(a j/(j+u))), hg.sub (fun j => (i+off d s)*(a j/(j+off d s)))
        (fun j => (i+u)*(a j/(j+u))),hg.scale _ (fun j => a j/(j+off d s)),
        hg.scale _ (fun j => a j/(j+u)),h s (by omega)]
      change _ * (_ * 0 - _ * g (fun j => a j / (j + off d r))) = 0
      rw [h r le_rfl]
      ring
    let z : ℕ → ℝ := fun j => (w j * (j+u) - w i * (i+u))/((j:ℝ)-i)
    have e : g (fun j => b j * z j) = 0 := by
      simpa only [g,bi,zero_mul,mul_zero,zero_add] using ih b (r+1) hb z
    have rep (j : ℕ) :
        a j * w j = b j * z j + (w i * (i+u)) * (a j/(j+u)) := by
      by_cases hji : j = i
      · subst j
        rw [bi,zero_mul,zero_add]
        field_simp
      · have hi : (j:ℝ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
        unfold b z
        field_simp
        ring
    change g _ = 0
    simp_rw [rep]
    rw [hg.add (fun j => b j*z j) (fun j => (w i * (i+u)) * (a j/(j+u))),
      hg.scale _ (fun j => a j/(j+u)),e]
    change 0 + _ * g (fun j => a j / (j + off d r)) = 0
    rw [h r le_rfl,mul_zero,zero_add]

end CellAverage
