import GExtend
import GInterpolation

/-!
The four queried sites are numbered 0 to 3, with minimizer 4. The function
values in `Data` are the original values, before subtracting any quadratic.

The two certificates have the following interfaces in namespace Stationarity.

* NLower.lower (exported as Stationarity.lower) gives
  ∃ (x g : ℕ → V 3) (v : ℕ → ℝ), History x g ∧ Data x g v ∧
    Average.sq (x 0) < D ^ 2 ∧ Average.sq (g 3) = 1.
* NUpper.upper (exported as Stationarity.upper) takes
  (p : History x g) (t : Data x g v) and gives
  Average.sq (g 3) + tilt * E g ≤ (B + tilt * eps) * Average.sq (x 0).
-/

noncomputable section
namespace Stationarity
open Average

variable {d : ℕ}

def h (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => 14 / 9
  | 1 => 11 / 6
  | _ => 978 / 719

def D : ℝ := 1 + 14 / 9 + 11 / 6 + 978 / 719
def B : ℝ := 1 / D ^ 2
def eps : ℝ := 1 / 500
def tilt : ℝ := 384003 / 10000000000000

def E (g : ℕ → V d) : ℝ :=
  Average.sq (g 0) - Average.sq (g 3) + Average.sq (g 0 - g 3) + Average.sq (g 1 - g 3) + Average.sq (g 2 - g 3)

def C (p q x y : V d) : ℝ := dot q (x-y) + Average.sq (p-q) / 2

def Data (x g : ℕ → V d) (v : ℕ → ℝ) : Prop :=
  ∀ i j : Fin 5, C (g i.val) (g j.val) (x i.val) (x j.val) ≤ v i.val - v j.val

structure History (x g : ℕ → V d) : Prop where
  origin : x 4 = 0
  grad : g 4 = 0
  one : x 1 = x 0 - (14/9:ℝ) • g 0
  two : x 2 = x 1 - (11/6:ℝ) • g 1
  three : x 3 = x 2 - (978/719:ℝ) • g 2

lemma data_of_model {f : V d → ℝ} {G : V d → V d}
    (t : Model 0 f G) (x : ℕ → V d) :
    Data x (fun i => G (x i)) (fun i => f (x i)) := by
  intro i j
  have a := interp t le_rfl le_rfl (by norm_num) (x i.val) (x j.val)
  dsimp only [C]
  unfold Q at a
  linarith only [a]

end Stationarity
