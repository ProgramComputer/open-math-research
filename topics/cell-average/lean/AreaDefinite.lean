import ShiftMoments
import CellTrace
noncomputable section
namespace CellAverage

variable {k : ℕ} {p : Poly}

def shifted (p : Poly) (a b : ℕ) := p (fun i j => moment (i+a)*moment (j+b))

theorem Degree.test (hp : Degree k p) (a b : ℕ) (t : ℝ) :
    0 ≤ area (square p) + 2*t*shifted p a b + t^2 * (moment (a+a)*moment (b+b)) := by
  let r : Poly := fun w => t * w a b + p w
  have h : Degree ((2*(a+b+k))/2) r :=
    .step a b t (by omega) (hp.mono (by omega))
  have z := area_nonneg h.positiveSquare
  unfold area square r at z
  dsimp only at z
  rw [hp.add (fun i j => t * (moment (i+a)*moment (j+b)))
    (fun i j => p (fun s v => moment (i+s)*moment (j+v))),
    hp.scale t (fun i j => moment (i+a)*moment (j+b))] at z
  simp_rw [add_comm a, add_comm b] at z
  unfold area square shifted
  linarith only [z]

theorem moment_le (n : ℕ) : moment n ≤ 1 := by
  unfold moment endPt
  apply (div_le_one (by positivity)).mpr
  split <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem moment_nonneg (n : ℕ) : 0 ≤ moment n := by
  unfold moment endPt
  split <;> positivity

theorem Degree.of_area_zero (hp : Degree k p) (e : area (square p) = 0)
    (u v : ℕ → ℝ) : p (fun i j => u i*v j) = 0 := by
  apply hp.separate _ u v
  intro a b
  have z := hp.test a b (-shifted p a b)
  have l := mul_le_mul (moment_le (a+a)) (moment_le (b+b))
    (moment_nonneg _) zero_le_one
  have h := mul_le_mul_of_nonneg_left l (sq_nonneg (shifted p a b))
  change shifted p a b = 0
  nlinarith only [z,h,e]

end CellAverage
