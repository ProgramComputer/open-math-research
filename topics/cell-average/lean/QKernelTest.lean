import AuxTest
import BlockTest

noncomputable section
namespace CellAverage
open Finset

/-- The endpoint kernel of the block with x parity n and y even.
The even kernel increments in rowsTo apply to the y coordinate. -/
def qKernel (n : ℕ) (c d : ℝ) : Poly := swap (cornerKernel n d c)

/-- Value of the univariate tilted kernel at one. -/
def kernelValue (j : ℕ) (h : ℝ) := capacity j / (1 - h * capacity j)

/-- At i = 0 there is no earlier even layer to subtract. -/
def evenIncrement (d : ℝ) : ℕ → ℝ
  | 0 => kernelValue 0 d
  | i+1 => kernelValue (2*(i+1)) d - kernelValue (2*i) d

/-- The scalar sum for the optimizing rate. -/
def qSecular (n : ℕ) (c d : ℝ) :=
  ∑ i ∈ range (n/2+1), evenIncrement d i * kernelValue (n-2*i) c

/-- At every positive unequal weight the scalar equation is necessary,
and the endpoint kernels determine the normalized block optimizer. -/
def QKernelTest : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u → u < 1 →
    let c := (1+u)*blockRate n u
    let d := (1-u)*blockRate n u
    c*d*qSecular n c d = 1 ∧
    c*d*val (qKernel n c d) 1 1 = 1 ∧
    ∀ q, BlockRoot n u q → val q 1 1 = 1 → q = (fun w => c*d*qKernel n c d w)

end CellAverage
