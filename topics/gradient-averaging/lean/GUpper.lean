import GInterpolation
import GQuestion

/-! Common coordinates for the three certificates. The minimizer is site 4. -/
noncomputable section
namespace Average

variable {d : ℕ}

def steps (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => 14 / 9
  | 1 => 24 / 11
  | _ => 12 / 11

def cut : ℝ := 99 / 2110
def demonstrated : ℝ := 1173 / 25000

def C (p q x y : V d) : ℝ := dot q (x-y) + sq (p-q) / 2

def Data (x g : ℕ → V d) (v : ℕ → ℝ) : Prop :=
  ∀ i j, C (g i) (g j) (x i) (x j) ≤ v i - v j

structure History (x g : ℕ → V d) : Prop where
  origin : x 4 = 0
  grad : g 4 = 0
  one : x 1 = x 0 - (14/9:ℝ) • g 0
  two : x 2 = x 1 - (24/11:ℝ) • g 1
  three : x 3 = x 2 - (12/11:ℝ) • g 2

lemma data_of_model {f : V d → ℝ} {G : V d → V d}
    (h : Model 0 f G) (x : ℕ → V d) :
    Data x (fun i => G (x i)) (fun i => f (x i)) := by
  intro i j
  have a := interp h le_rfl le_rfl (by norm_num) (x i) (x j)
  dsimp only [C]
  unfold Q at a
  linarith only [a]

lemma weighted {x g : ℕ → V d} {v : ℕ → ℝ} (h : Data x g v)
    (i j : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ w * (v i - v j - C (g i) (g j) (x i) (x j)) :=
  mul_nonneg hw (sub_nonneg.mpr (h i j))

lemma square (p : V d) (w : ℝ) (hw : 0 ≤ w) : 0 ≤ w * sq p :=
  mul_nonneg hw (snn p)

end Average
